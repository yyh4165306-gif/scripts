'''网易云任务中心：纯 Cookie 单文件协议脚本。
依赖：pip install requests pycryptodome cryptography
登录：支持 MUSIC_U/完整 Cookie，也支持 GUI 短信验证码登录后自动提取 Cookie。
不包含第三方取码或自动登录链。
运行：python ncm_ck_tasks.py
查询：python ncm_ck_tasks.py --status（只查询，不执行奖励任务）
指定：python ncm_ck_tasks.py --tasks sign,chest,claim,like,follow,rain,lottery

NCM_LISTEN_COUNT=10：探索小众歌曲上限；默认协议取流并等待页面规定时长。
NCM_LISTEN_MODE=audio 可切换到系统播放器；默认 protocol 无需音频设备。
NCM_RAIN_ROUNDS=6：执行当前可参加的红包雨轮次（1~6），无机会即停。
NCM_MAX_DRAWS=30：每个活动每次最多消耗的已有抽奖次数（1~30）。
NCM_CHANCE_ROUNDS：可选次数领取轮数上限；默认只补足当天还可抽奖所需次数。
NCM_CHANCE_PARALLEL=1：三活动使用独立客户端同时领取次数。
NCM_CONCURRENCY=3：多账号并发数，最多 3 个账号同时运行（默认 1 顺序执行）。
NCM_AD_LAYERS=50：每笔基础奖励到账后续领服务端下发的阶梯，最多50层。
NCM_VIDEO_STAGES=50：看视频赚云贝执行至服务端无下一阶，最多50阶。
基础任务及翻倍均直接请求协议接口，不依赖 App、adb 或项目辅助模块。

青龙面板：
  1) 依赖管理安装：requests pycryptodome cryptography
  2) 环境变量 NCM_COOKIE 填 MUSIC_U 或完整 Cookie；多账号用 NCM_COOKIE1、NCM_COOKIE2……
     （编号变量从 1 到 99，也可用换行或 & 分隔多个账号）
  3) 定时任务命令：python3 ncm_ck_tasks.py
  4) 可选：PUSH_PLUS_TOKEN 推送汇总；NCM_TASKS 指定任务列表
'''

from __future__ import annotations
import argparse
import base64
import contextlib
from concurrent.futures import ThreadPoolExecutor
import ctypes
import gzip
import hashlib
import hmac
import json
import os
import re
import secrets
import ssl
import struct
import sys
import tempfile
import threading
import time
import uuid
import zlib
from datetime import (datetime, timezone, timedelta)
from decimal import (Decimal, InvalidOperation, ROUND_HALF_UP)
from pathlib import Path
from urllib.parse import (parse_qs, urlsplit, urlencode, unquote)
import requests
from requests.adapters import HTTPAdapter
from Crypto.Cipher import AES, PKCS1_v1_5
from Crypto.PublicKey import RSA
from Crypto.Util.Padding import pad, unpad
HOST = 'https://interface3.music.163.com'
UA = 'NeteaseMusic/9.6.22.261106194426(9006022);Dalvik/2.1.0 (Linux; U; Android 13; M2104K10AC Build/TP1A.220624.014)'
EAPI_KEY = b'e82ckenh8dichen8'
TASK_SITE = '300_rn-cloudshell-center@index'
DEFAULT_TASKS = 'sign,chest,reserve,claim,like,follow,listen,video,rain,chances,lottery,claim'
EXCLUDED_TASK_IDS = {6758460, 10795676}
TASK_NAMES = {'sign': '每日签到', 'chest': '定时宝箱', 'reserve': '预约领云贝', 'claim': '领取已完成任务', 'like': '红心歌曲', 'follow': '关注歌手', 'listen': '探索小众歌曲', 'video': '看视频赚云贝', 'rain': '红包雨', 'chances': '补足三活动次数', 'lottery': '三活动抽奖'}
GAME_STAGE_LABELS = {'刮刮乐阶梯奖励', '扭蛋抽大奖阶梯奖励', '翻卡送好礼阶梯奖励'}
BEIJING = timezone(timedelta(hours=8))
MAX_AD_LAYERS = 50
ACTIVITIES = (('刮刮乐', 4274502, '4e5d9fb87d594fb398639b6bb637a5c2', 'AD_INCOME_SCRATCH', '刮刮乐'), ('好运翻卡', 4268502, 'a90481e2a724423a8e5349798d8d6f6b', 'AD_INCOME_RAFFLE_FLIP', '翻卡'), ('扭蛋抽奖', 4236504, '719ea32c1bf14e5e9be0e2459ba507f9', 'AD_INCOME_GASHAPON', '扭蛋'))
GAME_CHANCES = {4274502: (70, 19, 1), 4268502: (81, 18, 3), 4236504: (88, 22, 1)}
DUN_PUBLIC_KEY = bytes.fromhex('30818902818100b4bd599215c5b62e4efd19ecf5380f7b3c16fe805e2fcc6ca88d3827805f7ea910c608985a78019234231dd649d89a6ebf0d6f0980b4cf4554bb759b2f1ce7dbe30750adeca5626bd02491e12070803a7cac74f5a58053ab202533a5e16fdf82fd2e26699992a25dee91b8df9e4aed7120adb3aefc2d25f956fc001f753ffeb30203010001')
NONCE_ALPHABET = b'0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ`~!@#$%^&*()-_=+|[]{};:\'",.<>/?'

def compact(value):
    return json.dumps(value, ensure_ascii=False, separators=(',', ':'))

def application_directory():
    """Return the persistent app directory instead of PyInstaller's temp folder."""

    if getattr(sys, 'frozen', False):
        return Path(sys.executable).resolve().parent
    return Path(__file__).resolve().parent

class TaskError(RuntimeError):
    pass

class ApiError(TaskError):
    def __init__(self, path, code):
        self.code = code
        super().__init__(f'{path} 返回 code={code}')


class AdSettlementUnknown(TaskError):
    pass

class SystemTrustAdapter(HTTPAdapter):
    '''Use the operating-system trust store without external CA bundle files.'''

    def __init__(self, *args, **kwargs):
        self._system_ssl_context = ssl.create_default_context()
        super().__init__(*args, **kwargs)

    def init_poolmanager(self, *args, **kwargs):
        kwargs['ssl_context'] = self._system_ssl_context
        return super().init_poolmanager(*args, **kwargs)

    def proxy_manager_for(self, proxy, **proxy_kwargs):
        proxy_kwargs['ssl_context'] = self._system_ssl_context
        return super().proxy_manager_for(proxy, **proxy_kwargs)


def request_error_detail(error, limit=320):
    '''Describe a failed request without exposing authentication headers.'''

    chain, seen = [], set()
    current = error
    while current is not None and id(current) not in seen:
        chain.append(current)
        seen.add(id(current))
        current = current.__cause__ or current.__context__
    root = chain[-1]
    name = type(error).__name__
    if root is not error:
        name += ' -> ' + type(root).__name__
    detail = ' '.join(str(root).split())
    if detail:
        return f'{name}: {detail[:limit]}'
    return name

def checked(body, path):
    if not isinstance(body, dict) or body.get('code') != 200:
        raise ApiError(path, body.get('code') if isinstance(body, dict) else 'invalid_json')
    return body

def walk_tasks(body):
    stack, result, seen = [body], [], set()
    while stack:
        obj = stack.pop()
        if isinstance(obj, dict):
            if obj.get('taskName') and obj.get('taskId'):
                key = obj['taskId'], obj.get('userTaskId')
                if key not in seen:
                    result.append(obj)
                    seen.add(key)
            stack.extend(obj.values())
        elif isinstance(obj, list):
            stack.extend(obj)
    return result

def claim_form(row):
    if row.get('completed') is not True or int(row.get('userTaskId') or 0) <= 0:
        return
    if row.get('status') != 100 or row.get('period') is None:
        return
    return {'period': row['period'], 'userTaskId': row['userTaskId'], 'depositCode': row.get('depositCode') or ''}

def encode_check_token(tid, timestamp=None, nonce=None):
    timestamp = int(time.time() * 1000) if timestamp is None else timestamp
    nonce = secrets.randbits(64) | 9223372036854775808 if nonce is None else nonce
    ts, rand = struct.pack('>Q', timestamp), struct.pack('>Q', nonce)
    mixed = bytearray()
    for a, b in zip(ts, rand):
        for shift in (4, 0):
            mixed.append(sum(((b >> shift + j & 1) << 2 * j | (a >> shift + j & 1) << 2 * j + 1 for j in range(4))))
    digest = hashlib.md5(bytes(mixed) + b'7pNRBg3m2HgFFIuxSjcxnlGvyRGAnrBY').digest()[:8]
    value = base64.b64encode(digest + mixed).decode('ascii')
    plain = compact({'r': 5, 'd': tid, 'b': value}).replace('/', '\\/').encode()
    table = bytes.fromhex('1f7df43c2030')
    return bytes((-(byte ^ table[i % 6]) & 255 for i, byte in enumerate(plain))).hex()

def token_fields(material, key=None):
    key = key or bytes((secrets.choice(NONCE_ALPHABET) for _ in range(16)))
    encrypted = PKCS1_v1_5.new(RSA.import_key(DUN_PUBLIC_KEY)).encrypt(key)
    content = AES.new(key, AES.MODE_ECB).encrypt(pad(material, 16))
    return {'rk': base64.b64encode(encrypted).decode(), 'rdata': base64.b64encode(content).decode()}

def _strip_cookie_remark(value):
    '''Extract the cookie payload from either cookie or remark#cookie input.'''

    first_equal = value.find('=')
    if first_equal >= 0:
        separator = value.rfind('#', 0, first_equal)
        if separator >= 0:
            payload = value[separator + 1:].lstrip()
            if payload:
                return payload
        return value
    if '#' in value:
        payload = value.rsplit('#', 1)[1].strip()
        if payload:
            return payload
    return value

def auth_cookies(value):
    '''Accept MUSIC_U, full Cookie, or remark#cookie without guessing other keys.'''

    if isinstance(value, str):
        if any((c in value for c in '\r\n\x00')):
            raise TaskError('单账号登录态不能含换行或控制字符')
    value = value.strip()
    value = _strip_cookie_remark(value)
    if value.lower().startswith('cookie:'):
        value = value[7:].strip()
    if value and '=' not in value and ';' not in value:
        if not any((c.isspace() for c in value)):
            return {'MUSIC_U': value}
    cookies = {}
    for part in value.split(';'):
        if not part.strip():
            continue
        key, separator, item = part.strip().partition('=')
        if not separator or not key or any((c.isspace() for c in key)):
            raise TaskError('登录态格式错误，请填写 MUSIC_U 值或完整 Cookie')
        if key == 'MUSIC_U' and key in cookies and cookies[key] != item:
            raise TaskError('同一行存在多个不同的 MUSIC_U')
        cookies[key] = item
    if cookies.get('MUSIC_U'):
        if any((c.isspace() for c in cookies['MUSIC_U'])):
            raise TaskError('登录态必须是 MUSIC_U 值，或含 MUSIC_U 的完整 Cookie')
    return cookies

def parse_cookie_values(source):
    '''Parse one CK per line or a Qinglong environment export.'''

    text = source.lstrip('﻿ \t\r\n')
    if text.startswith(('[', '{')):
        return parse_qinglong_cookies(source)
    values = [line.strip() for line in text.splitlines()
         if line.strip()
         if not line.lstrip().startswith('#')]
    if not values:
        raise TaskError('账号配置为空，请填写 MUSIC_U 值')
    for index, value in enumerate(values, 1):
        try:
            auth_cookies(value)
        except TaskError as error:
            raise TaskError(f'账号{index}：{error}') from None
    return list(dict.fromkeys(values))

QINGLONG_CK_NAME = re.compile('^(?:NCM_)?(?:CK|COOKIE|MUSIC_U)\\d*$', re.IGNORECASE)

def _qinglong_rows(payload):
    if isinstance(payload, list):
        return payload
    if not isinstance(payload, dict):
        return []
    for key in ('data', 'variables', 'envs', 'items'):
        rows = payload.get(key)
        if not isinstance(rows, list):
            continue
        return rows
    if 'name' in payload and 'value' in payload:
        return [payload]
    return [{'name': name, 'value': value} for name, value in payload.items()]

def parse_qinglong_cookies(source):
    '''Extract CK variables from Qinglong JSON exports without exposing values.'''

    try:
        payload = json.loads(source.lstrip('﻿ \t\r\n'))
    except (TypeError, ValueError):
        raise TaskError('青龙导出格式不是有效 JSON') from None
    values = []
    for row in _qinglong_rows(payload):
        if not isinstance(row, dict):
            continue
        name = str(row.get('name') or row.get('key') or '').strip()
        if not QINGLONG_CK_NAME.fullmatch(name):
            continue
        value = row.get('value')
        if not isinstance(value, str):
            continue
        remark = str(row.get('remarks') or row.get('remark') or '').strip()
        prefix = ''
        if remark:
            try:
                country_code, phone = normalize_sms_phone(remark)
            except TaskError:
                pass
            else:
                prefix = format_phone_display(country_code, phone) + '#'
        for line in value.splitlines():
            line = line.strip()
            if not line:
                continue
            values.append(line if cookie_phone(line) else prefix + line)
        continue
    if not values:
        raise TaskError('青龙导出中没有找到 NCM_COOKIE、NCM_MUSIC_U 或编号 CK 变量')
    return parse_cookie_values('\n'.join(values))

APPLE_IOS_VERSIONS = ('15.7.9', '16.7.10', '17.7.2', '18.6.2')

def apple_device_profile(seed):
    '''Build a stable, account-specific iPhone identity from one credential seed.'''

    digest = hashlib.sha256(('ncm-apple-device-v2:' + str(seed)).encode()).digest()
    ios_version = APPLE_IOS_VERSIONS[digest[0] % len(APPLE_IOS_VERSIONS)]
    def value(purpose, length=None):
        raw = hashlib.sha256(digest + purpose.encode()).digest()
        if length:
            return raw.hex()[:length]
        return raw

    return {'os': 'iPhone OS', 'osver': ios_version, 'appver': '9.6.27', 'buildver': '7684', 'channel': 'distribution', 'packageType': 'release', 'appkey': 'IuRPVVmc3WWul9fT', 'deviceId': value('device', 32), 'sDeviceId': value('sdevice', 32), 'idfa': str(uuid.UUID(bytes=value('idfa')[:16])).upper(), 'idfv': str(uuid.UUID(bytes=value('idfv')[:16])).upper(), 'machineid': value('machineid', 9).upper()}

def apple_user_agent(cookies):
    return f"NeteaseMusic {cookies.get('appver', '9.6.27')}/{cookies.get('buildver', '7684')} (iPhone; iOS {cookies.get('osver', '15.7.9')}; zh_CN)"

def protocol_cookies(source, uid=None):
    cookies = dict(source)
    platform = cookies.get('os', '').lower()
    profile = apple_device_profile(source['MUSIC_U'])
    apple_cookie = cookies.get('deviceId') and ('iphone' in platform or platform == 'ios')
    if not apple_cookie:
        for key in ('deviceId', 'sDeviceId', 'android_id', 'oaid', 'idfa', 'idfv', 'openudid', 'imei', 'aaid', 'mac', 'caid', 'machineid'):
            cookies.pop(key, None)
        cookies.update(profile)
    else:
        for key, value in profile.items():
            cookies.setdefault(key, value)
    cookies.update({'os': 'iPhone OS', 'osver': os.getenv('NCM_OS_VERSION') or cookies.get('osver') or profile['osver'], 'appver': os.getenv('NCM_APP_VERSION') or cookies.get('appver') or profile['appver'], 'buildver': os.getenv('NCM_BUILD_VERSION') or cookies.get('buildver') or profile['buildver'], 'deviceId': os.getenv('NCM_DEVICE_ID') or cookies.get('deviceId') or profile['deviceId'], 'sDeviceId': os.getenv('NCM_SDEVICE_ID') or (os.getenv('NCM_DEVICE_ID') if not apple_cookie else None) or cookies.get('sDeviceId') or profile['sDeviceId']})
    if any((any((c in str(value) for c in '\r\n\x00')) for value in cookies.values())):
        raise TaskError('设备参数含非法字符')
    return cookies

def account_device_id(uid=None, token=''):
    """Reproduce the working task script's stable account device identity."""

    identity = str(uid) if uid else 'credential:' + hashlib.sha256(token.encode()).hexdigest()
    return hashlib.sha256(('ncm-protocol-device-v1:' + identity).encode()).hexdigest()[:32]

def android_user_agent(cookies):
    return f"NeteaseMusic/{cookies.get('appver', '9.6.22')}.{cookies.get('buildver', '261106194426')}(9006022);Dalvik/2.1.0 (Linux; U; Android {cookies.get('osver', '13')}; M2104K10AC Build/TP1A.220624.014)"

def task_protocol_cookies(source, uid=None):
    '''Use the same Android task identity as Test\\云币任务_Aegis修复版.py.'''

    cookies = dict(source)
    platform = cookies.get('os', '').lower()
    automatic = not cookies.get('deviceId') or platform and platform != 'android'
    if automatic:
        for key in ('deviceId', 'sDeviceId', 'android_id', 'oaid', 'idfa', 'idfv', 'openudid', 'imei', 'aaid', 'mac', 'caid', 'machineid'):
            cookies.pop(key, None)
    device = os.getenv('NCM_DEVICE_ID') or cookies.get('deviceId') or account_device_id(uid, source['MUSIC_U'])
    sdevice = os.getenv('NCM_SDEVICE_ID') or (device if os.getenv('NCM_DEVICE_ID') else cookies.get('sDeviceId')) or device
    cookies.update({'deviceId': device, 'sDeviceId': sdevice, 'os': 'android', 'osver': os.getenv('NCM_OS_VERSION') or (None if automatic else cookies.get('osver')) or '13', 'appver': os.getenv('NCM_APP_VERSION') or (None if automatic else cookies.get('appver')) or '9.6.22', 'buildver': os.getenv('NCM_BUILD_VERSION') or (None if automatic else cookies.get('buildver')) or '261106194426'})
    if any((any((c in str(value) for c in '\r\n\x00')) for value in cookies.values())):
        raise TaskError('设备参数含非法字符')
    return cookies

ACCOUNT_IDENTITY_KEYS = ('os', 'osver', 'appver', 'buildver', 'channel', 'packageType', 'appkey', 'deviceId', 'sDeviceId', 'idfa', 'idfv', 'machineid')

def merge_account_identity(existing_cookie, incoming_cookie):
    """Keep an account's established device identity when its login Cookie rotates."""

    existing = protocol_cookies(auth_cookies(existing_cookie))
    updated = auth_cookies(incoming_cookie)
    for key in ACCOUNT_IDENTITY_KEYS:
        if existing.get(key):
            updated[key] = existing[key]
    return '; '.join((f'{key}={value}' for key, value in updated.items()))

class Client:
    def __init__(self, cookie):
        self._auth_cookies = auth_cookies(cookie)
        self.uid = None
        self.http = requests.Session()
        self.http.mount('https://', SystemTrustAdapter())
        self.http.headers.update({'Referer': 'https://music.163.com/', 'X-MUSIC-LOC-SITE': TASK_SITE})
        self._set_protocol_identity()
        self.task_behavior_seq = None
        self.avatar = ''

    def _set_protocol_identity(self):
        cookies = task_protocol_cookies(self._auth_cookies, self.uid)
        self.http.headers['Cookie'] = '; '.join((key + '=' + value for key, value in cookies.items()))
        self.http.headers['User-Agent'] = android_user_agent(cookies)

    def request(self, path, form=None, *, params=None, headers=None, strict=True, attempts=1):
        attempts = max(1, min(5, int(attempts)))
        for attempt in range(1, attempts + 1):
            try:
                response = self.http.request('GET' if form is None else 'POST', HOST + '/api' + path, params=params, data=form, headers=headers, timeout=(10, 25), allow_redirects=False)
                if response.status_code != 200:
                    raise ApiError(path, f'HTTP {response.status_code}')
                body = response.json()
            except requests.RequestException as error:
                if form is None and attempt < attempts:
                    delay = 0.8 * attempt
                    print(f'{path} 连接失败（{type(error).__name__}），{delay:.1f} 秒后进行第 {attempt}/{attempts - 1} 次重试', flush=True)
                    time.sleep(delay)
                    continue
                raise TaskError(f'{path} 请求结果未知：{request_error_detail(error)}') from None
            except ValueError as error:
                raise TaskError(f'{path} 返回内容不是有效 JSON：{type(error).__name__}') from None
            if strict:
                return checked(body, path)
            return body

    def data(self, path, params=None, *, attempts=1):
        return self.request(path, params=params, attempts=attempts)['data']

    def identity(self):
        body = self.request('/nuser/account/get', attempts=3)
        self.uid = (body.get('account') or {}).get('id')
        self.avatar = (body.get('profile') or {}).get('avatarUrl') or ''
        if not self.uid:
            raise TaskError('Cookie 已失效或未登录')
        self._set_protocol_identity()
        return self.uid

    def balance(self):
        amount = self.coin_info(attempts=3).get('amount')
        if type(amount) is not int:
            raise TaskError('余额字段异常')
        return amount

    def coin_info(self, attempts=1):
        data = self.data('/ad/listening/coin/center/coin/info', attempts=attempts)
        if not isinstance(data, dict):
            raise TaskError('云贝账户信息格式异常')
        return data

    def tasks(self):
        return walk_tasks(self.request('/new/yunbei/task/list/all', attempts=2))

    def task_bonus_context(self):
        data = self.data('/usertool/task/todo/query/v2')
        self.task_behavior_seq = data.get('behaviorSeqNo') if isinstance(data, dict) else None
        return self.task_behavior_seq

    def bonus_offer(self, amount, sequence, *, source=513):
        if type(amount) is not int or amount <= 0 or not isinstance(sequence, str) or not sequence:
            raise TaskError('缺少本次基础领奖的金额或权益序列')
        if source not in (504, 513):
            raise TaskError('奖励弹窗 source 未验证')
        rights = {'resource': {'worth': amount, 'hit': 1, 'bonusAmount': 0, 'isNewVersion': True, 'extraWorth': 0, 'extraBonus': 0}, 'popupNum': 0, 'rightType': 6, 'source': source}
        current = compact({'preRights': compact(rights), 'behaviorSeqNo': sequence})
        states = ad_popup_states(current, ad_device_profile(self))
        fields = {'positionCode': 'coin_center_bonus_reward', 'extJson': compact({'states': states})}
        if source == 504:
            return self.request('/link/position/show/resource', params=fields)
        return self.request('/link/position/show/resource', fields)

    def receipts(self):
        body = self.request('/new/yunbei/point/receipt', params={'limit': 100, 'offset': 0, 'total': 'false', 'userId': -1}, attempts=3)
        data = body.get('data')
        rows = data.get('list', []) if isinstance(data, dict) else data
        if not isinstance(rows, list):
            raise TaskError('云贝流水格式异常')
        return [{k: row.get(k) for k in ('id', 'pointCost', 'fixed', 'date')} for row in rows
             if isinstance(row, dict)]

    def daily_income(self, day=None, max_pages=100):
        """Read all of today's receipt pages; never label a truncated sum complete."""

        day = day or datetime.now(BEIJING).date().isoformat()
        seen, amount, count, pages = {}, 0, 0, 0
        complete, reason = False, '流水分页达到查询上限'
        for offset in range(0, max_pages * 100, 100):
            body = self.request('/new/yunbei/point/receipt', params={'limit': 100, 'offset': offset, 'total': 'false', 'userId': -1}, attempts=3)
            data = body.get('data')
            rows = data.get('list', []) if isinstance(data, dict) else data
            if not isinstance(rows, list):
                raise TaskError('当日流水格式异常')
            pages += 1
            has_more = body.get('hasmore', body.get('hasMore'))
            if has_more is None and isinstance(data, dict):
                has_more = data.get('hasmore', data.get('hasMore'))
            older, new_count = False, 0
            for row in rows:
                if not isinstance(row, dict) or row.get('id') is None:
                    raise TaskError('当日流水缺少标识')
                key = str(row['id'])
                value = row.get('pointCost'), row.get('date'), row.get('fixed')
                if key in seen:
                    if seen[key] != value:
                        raise TaskError('当日流水同一标识发生变化')
                    continue
                seen[key] = value
                new_count += 1
                try:
                    date = datetime.strptime(str(row.get('date')), '%Y-%m-%d').date().isoformat()
                except ValueError:
                    raise TaskError('当日流水日期格式异常') from None
                older = older or date < day
                if date != day:
                    continue
                if type(row.get('pointCost')) is not int:
                    raise TaskError('当日流水金额格式异常')
                if not row['pointCost'] > 0:
                    continue
                amount += row['pointCost']
                count += 1
            if older or has_more is False or (has_more is None and len(rows) < 100):
                complete, reason = True, ''
                break
            if rows and new_count:
                continue
            reason = '流水分页未推进'
            break
        return {'date': day, 'amount': amount, 'count': count, 'complete': complete, 'pages': pages, 'reason': reason}

    def withdrawal_history(self, day=None, max_pages=50):
        """Read today's successful withdrawals, including App-side actions."""

        day = day or datetime.now(BEIJING).date().isoformat()
        try:
            target = datetime.strptime(day, '%Y-%m-%d').date()
        except ValueError:
            raise TaskError('提现记录查询日期格式异常') from None
        seen = {}
        cash = Decimal('0')
        cloud_beans = Decimal('0')
        count = 0
        pages = 0
        complete = False
        reason = '提现记录分页达到查询上限'
        limit = 50
        date_formats = ('%Y.%m.%d %H:%M', '%Y.%m.%d %H:%M:%S', '%Y-%m-%d %H:%M', '%Y-%m-%d %H:%M:%S', '%Y.%m.%d', '%Y-%m-%d')
        for offset in range(0, max_pages * limit, limit):
            body = self.request('/ad/listening/new/yunbei/withdraw/history', params={'userId': -1, 'offset': offset, 'limit': limit, 'total': 'false'}, attempts=3)
            data = body.get('data') if isinstance(body, dict) else None
            if not (isinstance(data, dict) and isinstance(data.get('list'), list)):
                raise TaskError('提现记录格式异常')
            rows = data['list']
            pages += 1
            total = data.get('count')
            if total is not None:
                try:
                    total = int(total)
                except (TypeError, ValueError):
                    raise TaskError('提现记录总数格式异常') from None
                if total < 0:
                    raise TaskError('提现记录总数格式异常')
            older = False
            new_count = 0
            for row in rows:
                if not isinstance(row, dict):
                    raise TaskError('提现记录条目格式异常')
                order_no = str(row.get('orderNo') or '')
                signature = str(row.get('date') or ''), str(row.get('amount') or ''), str(row.get('status') or ''), str(row.get('title') or '')
                key = order_no or repr(signature)
                if key in seen:
                    if seen[key] != signature:
                        raise TaskError('同一提现记录的字段发生变化')
                    continue
                seen[key] = signature
                new_count += 1
                record_date = None
                raw_date = str(row.get('date') or '')
                for fmt in date_formats:
                    try:
                        record_date = datetime.strptime(raw_date, fmt).date()
                    except ValueError:
                        continue
                    break
                if record_date is None:
                    raise TaskError('提现记录日期格式异常')
                if record_date < target:
                    older = True
                    continue
                if record_date != target:
                    continue
                if str(row.get('status') or '').upper() != 'FINISH':
                    continue
                try:
                    amount = Decimal(str(row.get('amount')))
                except (InvalidOperation, TypeError, ValueError):
                    raise TaskError('提现记录金额格式异常') from None
                if not amount.is_finite() or amount <= 0:
                    raise TaskError('提现记录金额格式异常')
                cloud_beans += amount
                cash += amount / Decimal('10000')
                count += 1
                continue
            reached_end = total is not None and offset + len(rows) >= total
            short_page_means_end = total is None and len(rows) < limit
            if older or reached_end or short_page_means_end:
                complete, reason = True, ''
                break
            if rows and new_count:
                continue
            reason = '提现记录分页未推进'
            break
        cash_text = format(cash.normalize(), 'f')
        bean_text = int(cloud_beans) if cloud_beans == cloud_beans.to_integral_value() else format(cloud_beans.normalize(), 'f')
        return {'date': day, 'amount_cash': cash_text, 'amount_cloud_beans': bean_text, 'count': count, 'complete': complete, 'pages': pages, 'reason': reason}

    def fresh_token(self):
        material = compact({'source': 'round8', 'purpose': 'lottery-draw-v2', 'uid': self.uid}).encode()
        try:
            response = requests.post('https://ac.dun.163.com/v2/m/b', data={'d': compact(token_fields(material))}, headers={'User-Agent': self.http.headers['User-Agent']}, timeout=(10, 20), allow_redirects=False)
            response.raise_for_status()
            body = checked(response.json(), 'checkToken')
        except (requests.RequestException, ValueError):
            raise TaskError('获取 checkToken 失败') from None
        tid = (body.get('result') or {}).get('tid')
        if not isinstance(tid, str) or len(tid) != 32:
            raise TaskError('checkToken 响应缺少有效 tid')
        return encode_check_token(tid)

    def player_url(self, song_id):
        path = '/api/song/enhance/player/url/v1'
        payload = compact({'ids': compact([song_id]), 'level': 'standard', 'encodeType': 'mp3', 'e_r': False})
        digest = hashlib.md5(f'nobody{path}use{payload}md5forencrypt'.encode()).hexdigest()
        plain = f'{path}-36cd479b6b5-{payload}-36cd479b6b5-{digest}'.encode()
        encrypted = AES.new(EAPI_KEY, AES.MODE_ECB).encrypt(pad(plain, 16)).hex().upper()
        try:
            response = self.http.post(HOST + path.replace('/api/', '/eapi/', 1), data={'params': encrypted}, timeout=(10, 25), allow_redirects=False)
            response.raise_for_status()
            raw = response.content
            try:
                body = json.loads(raw)
            except (ValueError, UnicodeError):
                raw = unpad(AES.new(EAPI_KEY, AES.MODE_ECB).decrypt(raw), 16)
                body = json.loads(gzip.decompress(raw) if raw.startswith(b'\x1f\x8b') else raw)
        except (requests.RequestException, ValueError):
            raise TaskError('获取音频地址失败') from None
        return checked(body, path)['data']


def matched_receipts(before, after, labels):
    def snapshot(rows):
        result = {}
        if not isinstance(rows, list):
            raise TaskError('流水快照不是列表')
        for row in rows:
            value = row.get('id') if isinstance(row, dict) else None
            if not (type(value) is int and value > 0):
                if not (isinstance(value, str) and value.strip()):
                    raise TaskError('流水记录标识无效')
                if value.lstrip('-').isdigit() and not int(value) > 0:
                    raise TaskError('流水记录标识无效')
            key = str(value)
            fields = lambda r: tuple((r.get(k) for k in ('pointCost', 'fixed', 'date')))
            if key in result and fields(result[key]) != fields(row):
                raise TaskError('同一流水标识存在冲突记录')
            result.setdefault(key, row)
        return result

    old, new = snapshot(before), snapshot(after)
    common = old.keys() & new.keys()
    if old and not common:
        raise TaskError('前后流水快照没有共同基线')
    if any((any((old[key].get(field) != new[key].get(field) for field in ('pointCost', 'fixed', 'date'))) for key in common)):
        raise TaskError('基线流水记录发生变化')
    return [row for key, row in new.items()
         if key not in old
         if type(row.get('pointCost')) is int
         if row['pointCost'] > 0
         if isinstance(row.get('fixed'), str)
         if any((label in row['fixed'] for label in labels))]

def decode_object(value):
    if isinstance(value, dict):
        return value
    if not isinstance(value, str) or len(value) > 65536:
        return {}
    try:
        parsed = json.loads(value)
    except ValueError:
        return {}
    if isinstance(parsed, dict):
        return parsed
    return {}

def parse_ad_offer(url, layer, location, title='', *, include_context=False):
    if not isinstance(url, str) or len(url) > 65536:
        return
    try:
        parsed = urlsplit(url)
        if (parsed.scheme, parsed.netloc, parsed.path) != ('orpheus', 'nm', '/motivationAd/show'):
            return
        query = parse_qs(parsed.query)
        sources = query.get('source', [])
        if len(sources) != 1 or not sources[0].isdigit():
            return
        ext_values = query.get('ext', [])
        if len(ext_values) != 1:
            return
        ext = decode_object(ext_values[0])
        context = decode_object(ext.get('preExtraInfo'))
        rights = decode_object(context.get('preRights'))
        sequence = context.get('behaviorSeqNo') or rights.get('behaviorSeqNo')
        if not isinstance(sequence, str) or not sequence:
            return
        offered_source = int(sources[0])
        if rights.get('source') is not None and str(rights['source']) != sources[0]:
            return
        identity = hashlib.sha256(sequence.encode()).hexdigest()
        resource = decode_object(rights.get('resource'))
        offer = {'layer': layer, 'source': offered_source, 'context_id': identity, 'location': location, 'title': title if isinstance(title, str) else '', 'worth': resource.get('worth'), 'bonus_amount': resource.get('bonusAmount'), 'status': '等待协议结算'}
        if include_context:
            offer['_ext'] = ext
        return offer
    except (ValueError, TypeError):
        return

def extract_ad_followups(body, layer=1, *, include_context=False):
    if type(layer) is int:
        if not 1 <= layer <= MAX_AD_LAYERS:
            raise TaskError(f'广告层数必须在 1~{MAX_AD_LAYERS}')
    stack, offers, seen = [('', body, 0)], [], set()
    visited = 0
    while stack:
        location, obj, depth = stack.pop()
        visited += 1
        if depth > 12 or visited > 3000:
            continue
        if isinstance(obj, str):
            obj = decode_object(obj)
        if isinstance(obj, dict):
            if obj.get('rightsUpperLimit') is True:
                continue
            for key, value in obj.items():
                if key in ('gainFailPopup', 'gainFailSkipPopup'):
                    continue
                child = location + '.' + key
                if key in ('actionUrl', 'buttonUrl'):
                    offer = parse_ad_offer(value, layer, child, obj.get('title', ''), include_context=include_context)
                    if not offer:
                        continue
                    if offer['context_id'] in seen:
                        continue
                    seen.add(offer['context_id'])
                    offers.append(offer)
                elif isinstance(value, (dict, list)) or isinstance(value, str) and value.startswith('{'):
                    stack.append((child, value, depth + 1))
        elif isinstance(obj, list):
            stack.extend(((location + '[]', value, depth + 1) for value in obj))
    return offers

def public_ad_offer(offer):
    return {key: value for key, value in offer.items() if not key.startswith('_')}

def ad_reward_amount(offer):
    values = [offer.get('worth'), offer.get('bonus_amount')]
    if any((value is not None and (type(value) is not int or value < 0) for value in values)):
        return
    if offer.get('source') == 513:
        if (offer.get('bonus_amount') or 0) > 0:
            return offer['bonus_amount']
    amount = sum((value for value in values if value is not None))
    if amount > 0:
        return amount

AEGIS_STATIC_KEY = bytes.fromhex('ab1d5a430f6bb04a3f01e81ddd72bd916d5ce591248ac128714806d7f8fb1b84')
AEGIS_SIGN_KEY = b'mUHCwVNWJbunMqAHf5MImuirT6plvs6VSFW62MGHstFQxhBGdEoIhLItH3djc4+FB/OKty3+lL2rGeoFBpVe5g=='
SMS_COUNTRY_CODE_DEFAULT = '86'

def normalize_sms_phone(phone, country_code=SMS_COUNTRY_CODE_DEFAULT):
    '''Normalize a user-entered mobile number without storing or echoing it.'''

    if not (isinstance(phone, str) and isinstance(country_code, str)):
        raise TaskError('手机号或国家/地区区号格式不正确')
    code_text = country_code.strip().lstrip('+')
    if not (code_text.isdigit() and 1 <= len(code_text) <= 4):
        raise TaskError('国家/地区区号必须是 1 到 4 位数字')
    text = ''.join((ch for ch in phone.strip() if ch not in ' -()'))
    explicit_international = text.startswith('+') or text.startswith('00')
    if text.startswith('+'):
        text = text[1:]
    elif text.startswith('00'):
        text = text[2:]
    if not (text.isdigit() and 4 <= len(text) <= 15):
        raise TaskError('手机号必须是 4 到 15 位数字')
    if explicit_international and text.startswith(code_text) and len(text) > len(code_text) + 3:
        text = text[len(code_text):]
    return code_text, text

def format_phone_display(country_code, phone):
    country_code = str(country_code).strip().lstrip('+')
    phone = str(phone).strip()
    return f'+{country_code} {phone}'

def cookie_phone(value):
    '''Return the full bound phone number stored before a cookie remark separator.'''

    if not isinstance(value, str):
        return ''
    first_equal = value.find('=')
    if first_equal <= 0:
        return ''
    separator = value.rfind('#', 0, first_equal)
    if separator < 0:
        return ''
    remark = value[:separator].strip()
    try:
        country_code, phone = normalize_sms_phone(remark)
    except TaskError:
        return ''
    return format_phone_display(country_code, phone)

def cookie_with_phone(cookie, phone, country_code=SMS_COUNTRY_CODE_DEFAULT):
    '''Bind a phone number to one CK without changing the credential payload.'''

    country_code, phone = normalize_sms_phone(phone, country_code)
    payload = _strip_cookie_remark(str(cookie)).strip()
    auth_cookies(payload)
    return f'{format_phone_display(country_code, phone)}#{payload}'

def validate_sms_captcha(value):
    text = str(value).strip() if value is not None else ''
    if not (text.isdigit() and 4 <= len(text) <= 8):
        raise TaskError('短信验证码必须是 4 到 8 位数字')
    return text

def legacy_form(path, fields):
    text = compact(fields)
    digest = hashlib.md5(('nobody' + path + 'use' + text + 'md5forencrypt').encode()).hexdigest()
    plain = (path + '-36cd479b6b5-' + text + '-36cd479b6b5-' + digest).encode()
    return {'params': AES.new(EAPI_KEY, AES.MODE_ECB).encrypt(pad(plain, 16)).hex().upper()}

def decode_protocol_response(raw):
    '''Decode plaintext, AES-ECB, or gzip-compressed protocol responses.'''

    if len(raw) > 4194304:
        raise TaskError('协议响应超过 4MB')
    candidates = [raw]
    try:
        candidates.append(unpad(AES.new(EAPI_KEY, AES.MODE_ECB).decrypt(raw), 16))
    except (ValueError, KeyError):
        pass
    for candidate in candidates:
        payloads = [candidate]
        if candidate.startswith(b'\x1f\x8b'):
            try:
                payloads.append(gzip.decompress(candidate))
            except (OSError, zlib.error):
                continue
        for payload in payloads:
            if len(payload) > 4194304:
                continue
            try:
                body = json.loads(payload.decode('utf-8'))
            except (ValueError, UnicodeError):
                continue
            if not isinstance(body, dict):
                raise TaskError('协议响应不是对象')
            return body
    try:
        compressed = unpad(AES.new(EAPI_KEY, AES.MODE_ECB).decrypt(raw), 16)
        stream = zlib.decompressobj(16 + zlib.MAX_WBITS)
        plain = stream.decompress(compressed, 4194305)
        if len(plain) <= 4194304 and stream.eof and not stream.unused_data:
            body = json.loads(plain.decode('utf-8'))
            if isinstance(body, dict):
                return body
    except (ValueError, UnicodeError, zlib.error):
        raise TaskError('协议响应解码失败')
    raise TaskError('协议响应解码失败')

def _protocol_error_message(body, operation):
    code = body.get('code')
    messages = {400: '手机号或国家/地区区号格式不正确', 501: '验证码发送过于频繁，请稍后再试', 502: '短信验证码已失效，请重新获取', 503: '短信验证码错误或已过期', 509: '请求过于频繁，请稍后再试', -462: '网易云触发风控，请稍后再试，或改用 CK'}
    message = messages.get(code)
    if message:
        return f'{operation}失败：{message}'
    if code in (401, 403):
        return f'{operation}失败：登录接口拒绝访问，请稍后再试'
    return f'{operation}失败：接口返回 code={code}'

def _cookie_header_from_session(session, response=None, defaults=None):
    values = dict(defaults or {})
    response_cookies = getattr(response, 'cookies', None)
    if response_cookies is not None:
        for cookie in response_cookies:
            values[cookie.name] = cookie.value
    for cookie in session.cookies:
        if not cookie.name:
            continue
        if cookie.name not in values:
            values[cookie.name] = cookie.value
    music_u = values.get('MUSIC_U')
    if music_u:
        if any((ch in music_u for ch in '\r\n\x00')):
            raise TaskError('登录成功但响应中没有有效的 MUSIC_U')
    ordered = ['MUSIC_U', '__csrf']
    ordered.extend(sorted((name for name in values if name not in ordered)))
    parts = []
    for name in ordered:
        value = values.get(name)
        if value is not None:
            if any((ch in name + value for ch in '\r\n\x00')):
                continue
        parts.append(f'{name}={value}')
    return '; '.join(parts)

class SmsLoginClient:
    '''App eAPI SMS login with a stable iPhone identity per phone number.'''

    def __init__(self, session=None, device_id=None, identity_seed=None):
        self.http = session or requests.Session()
        if hasattr(self.http, 'mount'):
            self.http.mount('https://', SystemTrustAdapter())
        self._device_override = device_id
        self._identity_seed = identity_seed
        self._profiles = {}
        self.device_id = device_id
        self.http.headers.update({'Accept': '*/*', 'Accept-Language': 'zh-Hans;q=1, en;q=0.9', 'Content-Type': 'application/x-www-form-urlencoded'})

    def _identity(self, phone, country_code):
        key = str(country_code), str(phone)
        profile = self._profiles.get(key)
        if profile is not None:
            return profile
        seed = self._identity_seed or f'ncm-sms-apple:{key[0]}:{key[1]}'
        profile = apple_device_profile(seed)
        if self._device_override:
            digest = hashlib.sha256(f'{self._device_override}:{key[0]}:{key[1]}'.encode()).digest()
            profile['deviceId'] = digest.hex()[:32]
            profile['sDeviceId'] = hashlib.sha256(digest + b':sdevice').hexdigest()[:32]
        self._profiles[key] = profile
        self.device_id = profile['deviceId']
        return profile

    @staticmethod
    def _stable_number(material, purpose, length=32):
        return hashlib.sha256((purpose + ':' + material).encode()).hexdigest()[:length]

    @classmethod
    def _identity_cookies(cls, profile):
        material = profile['deviceId']
        nnid = cls._stable_number(material, 'nnid')
        stamp = 1577836800000 + int.from_bytes(hashlib.sha256((material + ':stamp').encode()).digest()[:6], 'big') % 31536000000
        appid_text = hashlib.sha384(('ncm-sms-appid:' + material).encode()).hexdigest()
        return {'_ntes_nnid': f'{nnid},{stamp}', '_ntes_nuid': cls._stable_number(material, 'nuid'), '__remember_me': 'true', 'ntes_kaola_ad': '1', 'os': profile['os'], 'osver': profile['osver'], 'appver': profile['appver'], 'buildver': profile['buildver'], 'channel': profile['channel'], 'packageType': profile['packageType'], 'appkey': profile['appkey'], 'deviceId': profile['deviceId'], 'sDeviceId': profile['sDeviceId'], 'idfa': profile['idfa'], 'idfv': profile['idfv'], 'machineid': profile['machineid'], 'NMTID': '00O' + cls._stable_number(material, 'nmtid', 32), 'URS_APPID': (appid_text * 2)[:192].upper()}

    @classmethod
    def _request_headers(cls, cookies, profile):
        return {'Cookie': '; '.join((f'{name}={value}' for name, value in cookies.items())), 'User-Agent': apple_user_agent(profile), 'Accept': '*/*', 'Accept-Language': 'zh-Hans;q=1, en;q=0.9', 'Content-Type': 'application/x-www-form-urlencoded', 'x-aeapi': 'true', 'x-appkey': profile['appkey'], 'x-appver': profile['appver'], 'x-buildver': profile['buildver'], 'x-os': profile['os'], 'x-osver': profile['osver'], 'x-deviceid': profile['deviceId'], 'x-sdeviceid': profile['sDeviceId'], 'x-idfa': profile['idfa'], 'x-idfv': profile['idfv'], 'x-machineid': profile['machineid'], 'x-urs-appid': cookies['URS_APPID'], 'x-login-chain-id': f"v1_{profile['deviceId']}_iOS_login_{int(time.time() * 1000)}"}

    @staticmethod
    def _response_code(body):
        try:
            return int(body.get('code'))
        except (TypeError, ValueError):
            return

    def _post(self, path, fields, profile, cookies):
        if not path.startswith('/eapi/'):
            raise TaskError('短信登录接口路径配置错误')
        api_path = '/api/' + path[len('/eapi/'):]
        try:
            response = self.http.post(HOST + path, data=legacy_form(api_path, fields), headers=self._request_headers(cookies, profile), timeout=(10, 30), allow_redirects=False)
        except requests.RequestException as error:
            raise TaskError(f'短信登录网络请求失败：{request_error_detail(error)}') from None
        if response.status_code not in (200, 400, 406):
            raise TaskError(f'短信登录接口返回 HTTP {response.status_code}')
        try:
            body = decode_protocol_response(response.content)
        except TaskError:
            if response.status_code == 406:
                raise TaskError('操作频繁，请稍后再试') from None
            raise TaskError('短信登录接口响应格式异常') from None
        if not isinstance(body, dict):
            raise TaskError('短信登录接口响应不是对象')
        return body, response

    def send_captcha(self, phone, country_code=SMS_COUNTRY_CODE_DEFAULT):
        '''Send exactly one App SMS code; callers must not retry this call.'''

        country_code, phone = normalize_sms_phone(phone, country_code)
        profile = self._identity(phone, country_code)
        cookies = self._identity_cookies(profile)
        body, _response = self._post('/eapi/sms/captcha/sent', {'cellphone': phone, 'ctcode': country_code, 'secrete': 'music_middleuser_pclogin'}, profile, cookies)
        code = self._response_code(body)
        if code == 200:
            return True
        if code == 400:
            raise TaskError('手机号或国家/地区区号格式不正确')
        if code in (406, 509):
            raise TaskError('验证码请求过于频繁，请稍后再试')
        if code in (401, 403):
            raise TaskError('验证码接口拒绝访问，请稍后再试')
        if code == -462:
            raise TaskError('验证码发送被网易云风控拦截，请稍后再试，或改用 CK')
        raise TaskError(f"验证码发送请求未被服务端受理（code={code or '未知'}）")

    def login(self, phone, captcha, country_code=SMS_COUNTRY_CODE_DEFAULT):
        '''Verify one SMS code and obtain MUSIC_U through the App eAPI.'''

        country_code, phone = normalize_sms_phone(phone, country_code)
        captcha = validate_sms_captcha(captcha)
        profile = self._identity(phone, country_code)
        cookies = self._identity_cookies(profile)
        body, response = self._post('/eapi/w/login/cellphone', {'type': '1', 'https': 'true', 'phone': phone, 'countrycode': country_code, 'captcha': captcha, 'remember': 'true', 'secureCaptcha': ''}, profile, cookies)
        code = self._response_code(body)
        if code != 200:
            if code in (501, 502, 503):
                raise TaskError('短信验证码错误或已过期')
            if code in (406, 509):
                raise TaskError('验证码校验过于频繁，请稍后再试')
            if code in (401, 403):
                raise TaskError('登录接口拒绝访问，请稍后再试')
            if code == -462:
                raise TaskError('登录被网易云风控拦截，请稍后再试，或改用 CK')
            if code in (8810, 8820, 8830, 8860):
                raise TaskError('登录需要额外安全验证，请稍后重试或改用 CK')
            raise TaskError(f"验证码登录未被服务端受理（code={code or '未知'}）")
        try:
            cookie = _cookie_header_from_session(self.http, response=response, defaults=cookies)
            result = auth_cookies(cookie)
            result.update(profile)
            result = protocol_cookies(result)
        except TaskError:
            raise TaskError('登录接口已返回成功，但响应中没有有效的 MUSIC_U') from None
        return '; '.join((f'{name}={value}' for name, value in result.items()))

    def close(self):
        try:
            self.http.close()
            return
        except Exception:
            return


def ad_device_profile(client):
    cookies = dict((part.strip().split('=', 1) for part in client.http.headers['Cookie'].split(';')
         if '=' in part))
    device = os.getenv('NCM_DEVICE_ID') or cookies.get('deviceId', '')
    is_apple = 'iphone' in cookies.get('os', '').lower()
    model = 'iPhone' if is_apple else 'M2104K10AC'
    web_ua = client.http.headers['User-Agent'] if is_apple else f"Mozilla/5.0 (Linux; Android {cookies.get('osver', '13')}; M2104K10AC Build/TP1A.220624.014; wv) AppleWebKit/537.36 (KHTML, like Gecko) Version/4.0 Chrome/104.0.5112.97 Mobile Safari/537.36 NeteaseMusic/{cookies.get('appver', '9.6.22')}.{cookies.get('buildver', '261106194426')}"
    profile = {'terminal': model, 'network': 1, 'op': 2, 'dev_type': 1, 'resolution': {'width': 1179, 'height': 2556} if is_apple else {'width': 1080, 'height': 2260}, 'adReqId': '', 'memory': '5720305664', 'disk': '115232178176', 'mobilename': model, 'ipv4': '', 'ipv6': '', 'android_id': cookies.get('android_id', ''), 'idfa': cookies.get('idfa', ''), 'idfv': cookies.get('idfv', ''), 'machineid': cookies.get('machineid', ''), 'manufacturer': 'Apple' if is_apple else 'Redmi', 'lbs': compact({'latitude': '4.9E-324', 'longitude': '4.9E-324'}), 'opensdkVer': 638067200, 'wxApiVer': '0', 'wxInstalled': False, 'supportWechatCanvas': True, 'supportQuickApp': True, 'oaid': cookies.get('oaid', ''), 'newAgent': web_ua, 'useragent': web_ua, 'teenMode': False, 'homePageType': 1, 'sourceFrame': 'note', 'subOsName': '', 'subOsVersion': '', 'adDeviceId': device, 'extDevJson': compact({'ad_device_id': device}), 'bootMark': '', 'updateMark': '', 'vipRight': False, 'isNativeSampling': False}
    path = os.getenv('NCM_AD_PROFILE')
    if path:
        try:
            extra = json.loads(Path(path).read_text(encoding='utf-8-sig'))
            if not isinstance(extra, dict) or set(extra) - set(profile):
                raise ValueError('invalid_profile')
            profile.update(extra)
        except (OSError, ValueError):
            raise TaskError('NCM_AD_PROFILE 必须是设备参数 JSON 对象') from None
    profile['adReqId'] = f'{client.uid}_{int(time.time() * 1000)}_{secrets.randbelow(10000):04d}'
    return profile

def ad_popup_states(current, profile):
    ad_ext = dict(profile)
    ad_ext.update({key: '' for key in ('idfa', 'openudid', 'imei', 'aaid', 'mac', 'caid')})
    ad_ext['ext'] = {key: profile[key] for key in ('teenMode', 'homePageType', 'sourceFrame', 'opensdkVer', 'supportQuickApp', 'supportWechatCanvas', 'subOsName', 'subOsVersion', 'wxApiVer', 'wxInstalled')}
    ads = compact({'globalAlert': compact({'adExtJson': ad_ext})})
    return {'listeningRightsInfo': {'prev': '', 'current': current}, 'adsExtJsonMap': {'prev': '', 'current': ads}}

class AegisSession:
    '''Fresh public-key bootstrap and C/S/R; no captured session or App memory.'''

    def __init__(self, client):
        self.client = client
        cookies = dict((part.strip().split('=', 1) for part in client.http.headers['Cookie'].split(';')
             if '=' in part))
        device = os.getenv('NCM_DEVICE_ID') or cookies.get('deviceId', '')
        sdevice = os.getenv('NCM_SDEVICE_ID') or cookies.get('sDeviceId') or device
        self.headers = {'x-music-u': cookies['MUSIC_U'], 'x-deviceid': device, 'x-sdeviceid': sdevice, 'x-os': 'android', 'x-osver': cookies.get('osver', '13'), 'x-appver': cookies.get('appver', '9.6.22'), 'x-buildver': cookies.get('buildver', '261106194426'), 'User-Agent': client.http.headers['User-Agent'], 'x-aeapi': 'true', 'Accept-Encoding': 'identity', 'Content-Type': 'application/x-www-form-urlencoded'}
        if any((any((c in value for c in '\r\n\x00')) for value in self.headers.values())):
            raise TaskError('设备参数含非法字符')
        self.sid, self.outer, self.peer, self.version, self.sk = '', b'', b'', '', ''
        self.ready = False
        self.trace = []

    def transport(self, wire_path, form, *, encrypted=False):
        headers = dict(self.headers)
        if encrypted:
            headers['X-Client-Enc-State'] = 'ENCRYPTED'
        try:
            response = self.client.http.post(HOST + wire_path, params={'e_r': 'true'}, data=form, headers=headers, timeout=(10, 25), allow_redirects=False)
        except requests.RequestException as error:
            raise TaskError(f'{wire_path} 请求结果未知：{type(error).__name__}，不重试') from None
        h = response.headers
        sid, key = h.get('x-encr-ssid', ''), h.get('x-encr-sskey', '')
        if bool(sid) != bool(key):
            changed = sid and sid != self.sid or key and key.encode() != self.outer
            if changed:
                self.ready = False
                raise TaskError('Aegis 收到变化的半会话，停止且不重试')
        elif sid and key:
            if len(key.encode()) not in (16, 24, 32):
                self.ready = False
                raise TaskError('Aegis 会话密钥长度异常')
            self.sid, self.outer = sid, key.encode()
        status = h.get('x-ud-sts')
        if response.status_code != 200 or status and status != '200':
            self.ready = False
            raise ApiError(wire_path, f'HTTP {response.status_code}/Aegis {status}')
        body = decode_protocol_response(response.content)
        self.trace.append({'route': wire_path, 'code': body.get('code')})
        return checked(body, wire_path)

    def legacy(self, path, fields):
        return self.transport('/eapi' + path, legacy_form('/api' + path, dict(fields, e_r=True, header='{}')))

    def bootstrap(self):
        nonce = ''.join((str(secrets.randbelow(10)) for _ in range(16)))
        stamp = str(int(time.time() * 1000))
        signature = base64.b64encode(hmac.new(AEGIS_SIGN_KEY, (stamp + nonce).encode(), hashlib.sha256).digest()).decode()
        form = {'currentKeyVersion': '', 'timestamp': stamp, 'nonce': nonce, 'signature': signature, 'requestType': 'active', 't1': '', 't2': '', 'os': self.headers['x-os'], 'appVersion': self.headers['x-appver'], 'deviceId': self.headers['x-deviceid'], 'uid': str(self.client.uid), 'header': '{}', 'e_r': True}
        data = self.transport('/eapi/bsr/sk/get', legacy_form('/api/bsr/sk/get', form))['data']
        try:
            expected = base64.b64encode(hmac.new(AEGIS_SIGN_KEY, (str(data['timestamp']) + nonce).encode(), hashlib.sha256).digest()).decode()
            if not hmac.compare_digest(expected, data['signature']):
                raise ValueError('bad_signature')
            doc = json.loads(unpad(AES.new(AEGIS_STATIC_KEY, AES.MODE_ECB).decrypt(base64.b64decode(data['encryptedData'], validate=True)), 16))
            self.peer = base64.b64decode(doc['publicKey'], validate=True)
            self.version, self.sk = doc['version'], doc['sk']
            if len(self.peer) != 32 or not self.version or not self.sk:
                raise ValueError('bad_peer')
        except (KeyError, TypeError, ValueError):
            raise TaskError('Aegis 公钥文档验证失败') from None
        self.outer, self.sid = secrets.token_bytes(16), ''
        result = self.transport('/xeapi/ad/listening/coin/center/coin/info', self.envelope({}), encrypted=True)
        self.ready = True
        return result

    def envelope(self, form):
        try:
            from cryptography.hazmat.primitives.asymmetric.x25519 import X25519PrivateKey, X25519PublicKey
            from cryptography.hazmat.primitives.serialization import Encoding, PublicFormat
        except ImportError:
            raise TaskError('纯协议翻倍需要 pip install cryptography') from None
        content = compact({'content': urlencode(form), 'queryString': 'e_r=true'}).encode()
        first = AES.new(AEGIS_STATIC_KEY, AES.MODE_ECB).encrypt(pad(content, 16))
        prefix = secrets.token_bytes(16)
        mixed = bytes((v ^ prefix[i & 15] for i, v in enumerate(first)))
        rotation = (prefix[0] & 15) % len(mixed)
        c = AES.new(self.outer, AES.MODE_ECB).encrypt(pad(prefix + mixed[rotation:] + mixed[:rotation], 16))
        private = X25519PrivateKey.generate()
        pub = private.public_key().public_bytes(Encoding.Raw, PublicFormat.Raw)
        shared = private.exchange(X25519PublicKey.from_public_bytes(self.peer))
        prk = hmac.new(bytes(32), shared, hashlib.sha256).digest()
        key = hmac.new(prk, pub + b'\x01', hashlib.sha256).digest()[:16]
        nonce = secrets.token_bytes(12)
        cipher = AES.new(key, AES.MODE_GCM, nonce=nonce)
        sealed, tag = cipher.encrypt_and_digest(base64.b64encode(self.outer) + b'|android|' + self.sk.encode())
        r = AES.new(AEGIS_STATIC_KEY, AES.MODE_ECB).encrypt(pad((self.version + '|' + self.sid).encode(), 16))
        return {'C': base64.urlsafe_b64encode(c).rstrip(b'=').decode(), 'S': base64.b64encode(pub + nonce + sealed + tag).decode(), 'R': base64.b64encode(r).decode()}

    def call(self, path, form):
        if not self.ready:
            self.bootstrap()
        return self.transport('/xeapi' + path, self.envelope(form), encrypted=True)


WITHDRAWAL_CHANNEL_LABELS = {'ALIPAY': '支付宝', 'BANK_CARD': '银行卡'}

def _withdrawal_decimal(value, field):
    try:
        number = Decimal(str(value))
    except (InvalidOperation, TypeError, ValueError):
        raise TaskError(f'提现额度字段异常：{field}') from None
    if not number.is_finite() or number < 0:
        raise TaskError(f'提现额度字段异常：{field}')
    return number

def _withdrawal_int(value, field):
    try:
        number = int(value)
    except (TypeError, ValueError):
        raise TaskError(f'提现额度字段异常：{field}') from None
    if number < 0:
        raise TaskError(f'提现额度字段异常：{field}')
    return number

def withdrawal_options(client, session=None):
    '''Read live withdrawal channels and thresholds without submitting anything.'''

    if not getattr(client, 'uid', None):
        client.identity()
    session = session or AegisSession(client)
    body = session.call('/ad/yunbei/center/withdrawal/info/v2', {'userId': client.uid})
    data = body.get('data') if isinstance(body, dict) else None
    if not isinstance(data, dict):
        raise TaskError('提现信息格式异常')
    amount = _withdrawal_int(data.get('amount'), 'amount')
    value = _withdrawal_decimal(data.get('value') if data.get('value') is not None else Decimal(amount) / 10000, 'value')
    channels = []
    for raw_channel in data.get('withdrawalChannels') or []:
        if not isinstance(raw_channel, dict):
            continue
        channel_type = str(raw_channel.get('channelType') or '').upper()
        if channel_type not in WITHDRAWAL_CHANNEL_LABELS:
            continue
        financial = raw_channel.get('financialInfo') or {}
        thresholds = []
        for raw_threshold in raw_channel.get('threshold') or []:
            if not isinstance(raw_threshold, dict):
                continue
            thresholds.append({'rank': _withdrawal_int(raw_threshold.get('rank'), 'rank'), 'cash': _withdrawal_decimal(raw_threshold.get('cash'), 'cash'), 'coin': _withdrawal_int(raw_threshold.get('coin'), 'coin'), 'has_stock': bool(raw_threshold.get('hasStock')), 'unlocked': bool(raw_threshold.get('unLocked')), 'withdrawal_text': str(raw_threshold.get('withdrawalText') or ''), 'hide_button': bool(raw_threshold.get('hideButton')), 'bonus_rank': bool(raw_threshold.get('bonusRank'))})
        channels.append({'channel_type': channel_type, 'label': WITHDRAWAL_CHANNEL_LABELS[channel_type], 'financial_authed': bool(financial.get('financialAuthed')), 'card_msg': str(financial.get('cardMsg') or ''), 'thresholds': thresholds})
        continue
    if not channels:
        raise TaskError('当前账号没有可用的提现通道')
    certificated = data.get('certificatedInfo') or {}
    return {'amount': amount, 'value': value, 'withdrawal_limit': bool(data.get('withdrawalLimit')), 'withdrawal_switch': data.get('withdrawalSwitch') is True, 'maintenance_text': str(data.get('maintenanceText') or ''), 'certificated': bool(certificated.get('certificated')), 'certificate_type': certificated.get('type'), 'channels': channels}

def validate_withdrawal_selection(info, rank, channel_type):
    '''Apply the server-visible eligibility checks before a single write.'''

    if not info.get('withdrawal_switch'):
        raise TaskError('提现通道当前未开放')
    if info.get('maintenance_text'):
        raise TaskError(info['maintenance_text'])
    if not info.get('certificated'):
        raise TaskError('账号未完成实名认证，不能提现')
    if info.get('withdrawal_limit'):
        raise TaskError('今日提现已达上限')
    channel_type = str(channel_type or '').upper()
    channel = next((row for row in info.get('channels') or []
         if row.get('channel_type') == channel_type), None)
    if channel is None:
        raise TaskError('所选提现通道不可用')
    if not channel.get('financial_authed'):
        raise TaskError(f"未绑定{channel['label']}收款账户")
    rank = _withdrawal_int(rank, 'rank')
    threshold = next((row for row in channel.get('thresholds') or []
         if row.get('rank') == rank), None)
    if threshold is None:
        raise TaskError('所选提现额度已变化，请刷新后重试')
    if threshold.get('hide_button'):
        raise TaskError('所选额度当前不可提现')
    if not threshold.get('has_stock'):
        raise TaskError('本时段提现额度已抢完')
    if not threshold.get('unlocked'):
        raise TaskError('所选提现额度尚未解锁')
    if threshold.get('withdrawal_text'):
        raise TaskError(threshold['withdrawal_text'])
    if info.get('amount', 0) < threshold.get('coin', 0):
        raise TaskError('云贝不足，无法提现所选额度')
    return channel, threshold

def withdraw_cloud_beans(client, rank, channel_type, *, session=None, info=None, request_id=None):
    '''Submit one withdrawal request. Network or business uncertainty is never retried.'''

    session = session or AegisSession(client)
    if info is None:
        info = withdrawal_options(client, session=session)
    channel, threshold = validate_withdrawal_selection(info, rank, channel_type)
    request_id = request_id or str(uuid.uuid4())
    if not re.fullmatch('[0-9a-f]{8}-[0-9a-f]{4}-4[0-9a-f]{3}-[89ab][0-9a-f]{3}-[0-9a-f]{12}', request_id, re.IGNORECASE):
        raise TaskError('提现请求标识格式错误')
    body = session.call('/ad/listening/coin/center/withdrawal', {'userId': client.uid, 'rank': threshold['rank'], 'channelType': channel['channel_type'], 'newVersion': True, 'reqId': request_id})
    data = body.get('data') if isinstance(body, dict) else None
    if not isinstance(data, dict):
        raise TaskError('提现结果格式异常，请先查看提现记录')
    origin = data.get('originRes') or {}
    origin_code = origin.get('code') if isinstance(origin, dict) else None
    origin_message = origin.get('message') if isinstance(origin, dict) else None
    if origin_code not in (None, 200):
        raise TaskError(str(origin_message or '提现失败，请稍后重试'))
    if not data.get('withdrawalOrder'):
        raise TaskError(str(origin_message or body.get('message') or '提现失败，请稍后重试'))
    after_info = None
    try:
        after_info = withdrawal_options(client, session=session)
    except TaskError:
        pass
    withdrawal_today = daily_withdrawal_status(client)
    if after_info:
        return {'channel_type': channel['channel_type'], 'channel_label': channel['label'], 'card_msg': channel['card_msg'], 'rank': threshold['rank'], 'cash': threshold['cash'], 'coin': threshold['coin'], 'withdraw_type': str(data.get('withdrawType') or ''), 'action_url': str(data.get('actionUrl') or ''), 'after_amount': after_info.get('amount') if after_info else None, 'after_value': after_info.get('value'), 'daily_withdrawal': withdrawal_today}
    return {'channel_type': None, 'channel_label': None, 'card_msg': None, 'rank': None, 'cash': None, 'coin': None, 'withdraw_type': None, 'action_url': None, 'after_amount': None, 'after_value': None, 'daily_withdrawal': withdrawal_today}

class ProtocolAdDriver:
    '''One live material, one monitor sequence, one settlement; never replays a gain.'''

    def __init__(self, client, timeout=30):
        self.client, self.timeout = client, timeout
        self.session = None
        self.expected = None
        self.quote = {}
        self.gain_confirmed = False
        self.trace = []

    def journal(self, offer):
        root = Path(os.getenv('NCM_STATE_DIR') or application_directory() / '.ncm-state')
        name = hashlib.sha256(str(self.client.uid).encode()).hexdigest()[:16]
        try:
            root.mkdir(parents=True, exist_ok=True)
            path = root / f"{name}-{offer['context_id']}.json"
            with path.open('x', encoding='utf-8') as handle:
                handle.write(compact({'context_id': offer['context_id'], 'source': offer['source'], 'started_ms': int(time.time() * 1000)}))
                handle.flush()
                os.fsync(handle.fileno())
        except FileExistsError:
            raise TaskError('该权益已有协议执行记录，本轮不重复提交') from None
        except OSError:
            raise TaskError('翻倍执行记录无法持久保存，未提交') from None

    @staticmethod
    def dev_info(profile, with_ext):
        info = dict(profile)
        if with_ext:
            info['ext'] = {key: profile[key] for key in ('teenMode', 'homePageType', 'sourceFrame', 'opensdkVer', 'supportQuickApp', 'supportWechatCanvas', 'subOsName', 'subOsVersion', 'wxApiVer', 'wxInstalled')}
        return compact(info)

    @staticmethod
    def ad_data(mat, ctx, gro, source, impressid, clickid, stamp, kind):
        deep = mat.get('urlV2') or mat.get('url') or ''
        data = {'absolutePosition': 0, 'adPosition': 400002, 'adSource': str(mat.get('adSource') or '1'), 'appState': 0, 'autoReportClick': False, 'clientTime': stamp, 'context_info': compact(ctx), 'dp_app_name': '京东' if 'jdmobile' in deep else '', 'dspid': str(ctx.get('dsp_id') or ''), 'id': mat.get('id'), 'imgs': [mat['picUrl']] if mat.get('picUrl') else [], 'impressid': impressid, 'incentiveClick': 0, 'is_install': 0, 'isNativeSampling': False, 'location': '10001', 'material_bottom': 0, 'material_unit_id': 0, 'monitors': mat.get('extMonitor') or [], 'offlineTime': mat.get('offlineTime'), 'onlineTime': mat.get('onlineTime'), 'pid': '', 'relativePosition': 0, 'requestid': mat.get('requestId'), 'resourceType': -1, 'rights_info': compact(gro.get('benefitStatsJson', '')), 'showTime': 0, 'source': source, 'text': str(mat.get('text') or ''), 'type': 400002, 'url': deep}
        info = decode_object(mat.get('extMonitorInfo'))
        if info:
            data['extMonitorInfo'] = info
        if kind in ('impress', 'click'):
            data.update(ad_loc=400002, adid=str(mat.get('ad_id') or ''), material=str(ctx.get('material_id') or ''), mspm=f'{stamp // 1000:08x}' + secrets.token_hex(8), page='motivational_video_ad', target='ad_video', schedule=str(mat.get('ad_id') or ''), serverreqid=ctx.get('req_id') or '')
        if kind in ('click', 'conversion', 'video2'):
            data['clickid'] = clickid
        return compact(data)

    def external_get(self, url):
        parsed = urlsplit(url)
        if parsed.scheme not in ('https', 'http') or not parsed.hostname or parsed.username or parsed.password:
            return
        try:
            with requests.get(url, headers={'User-Agent': self.client.http.headers['User-Agent']}, stream=True, timeout=(8, 10), allow_redirects=False) as response:
                next(response.iter_content(4096), b'')
                self.trace.append({'external': True, 'http_status': response.status_code})
        except requests.RequestException as error:
            self.trace.append({'external': True, 'error': type(error).__name__})

    def trackers(self, mat, key):
        for row in mat.get('extMonitor') or []:
            value = row.get(key) if isinstance(row, dict) else None
            for url in value if isinstance(value, list) else [value]:
                if not isinstance(url, str):
                    continue
                if url:
                    self.external_get(url)

    def execute(self, offer):
        self.expected = ad_reward_amount(offer)
        self.quote, self.gain_confirmed = {}, False
        profile = ad_device_profile(self.client)
        ext = json.loads(compact(offer['_ext']))
        pre = decode_object(ext.get('preExtraInfo'))
        rights = decode_object(pre.get('preRights'))
        rights.setdefault('adUniQueId', int(time.time() * 1000))
        pre['preRights'] = rights
        pre_raw = compact(pre)
        adext = dict(profile, source=offer['source'], backupUrl='', preExtraInfo=pre_raw, bizReportInfo=ext.get('bizReportInfo', ''), rightsCommonExt=ext.get('rightsCommonExt', compact({'entranceUrl': 'rn-cloudshell-center'})))
        if not self.session:
            self.session = AegisSession(self.client)
        trace_start = len(self.session.trace)
        if not self.session.ready:
            self.session.bootstrap()
        body = self.client.request('/ad/get', {'adextjson': compact(adext)}, params={'type_ids': '["400002_0"]'})
        mat = (body.get('ads') or {}).get('400002_0')
        if not isinstance(mat, dict) or not mat:
            raise TaskError('本次广告接口未下发素材')
        gro = decode_object(mat.get('generalRightsInfo'))
        rex_raw = gro.get('rightsExtJson')
        rex = decode_object(rex_raw)
        bound = rex.get('behaviorSeqNo') or decode_object(rex.get('preRights')).get('behaviorSeqNo')
        if not isinstance(bound, str) or hashlib.sha256(bound.encode()).hexdigest() != offer['context_id']:
            raise TaskError('广告素材未绑定本次权益，未发送监控或结算')
        if gro.get('source') != offer['source']:
            raise TaskError('广告素材 source 与本次入口不一致')
        resource = decode_object(decode_object(rex.get('preRights')).get('resource'))
        amount = ad_reward_amount({'source': offer['source'], 'worth': resource.get('worth'), 'bonus_amount': resource.get('bonusAmount')})
        if amount is None:
            raise TaskError('绑定素材缺少可核验的奖励金额')
        self.expected = amount
        try:
            rate = Decimal(str(self.client.coin_info().get('extraRate', 1)))
            if not rate.is_finite() or not (1 <= rate <= 10):
                raise ValueError('invalid_rate')
            scaled = Decimal(amount) * rate
            adjusted = int(scaled)
            rounded = int(scaled.quantize(Decimal('1'), rounding=ROUND_HALF_UP))
        except (InvalidOperation, ValueError, TypeError):
            raise TaskError('云贝加成比例异常，未提交结算') from None
        candidates = {amount, adjusted}
        if offer['source'] in (58, 501):
            candidates.add(rounded)
        candidates = sorted(candidates)
        self.expected = candidates[0] if len(candidates) == 1 else tuple(candidates)
        self.quote = {'material_amount': amount, 'account_extra_rate': str(rate), 'receipt_amounts': candidates}
        ctx = decode_object(decode_object(mat.get('extJson')).get('contextInfo'))
        if not ctx.get('req_id'):
            raise TaskError('广告素材缺少请求标识')
        show = float(mat.get('showTime') or 5)
        dwell = max(float(gro.get('clickStayTime') or 0) + float(gro.get('clickStayTimeExtend') or 0), float(gro.get('delayPopTime') or 0))
        if not (0 <= show <= 600) or not (0 <= dwell <= 600):
            raise TaskError('服务端广告时长超出可执行范围')
        self.journal(offer)
        now = lambda: int(time.time() * 1000)
        start = now()
        impressid = f"{profile['adReqId']}_{start // 1000}_{secrets.randbelow(100):02d}"
        data = lambda kind, stamp, click='': self.ad_data(mat, ctx, gro, offer['source'], impressid, click, stamp, kind)
        def video(stage, stamp, click=''):
            return self.session.call('/ad/monitor/incentive/video', {'dev_info': self.dev_info(profile, True), 'incentive_video': compact({'stageType': stage, 'playDuration': 0, 'videoDuration': int(show)}), 'ad_data': data('video' if stage == 1 else 'video2', stamp, click)})

        self.session.legacy('/ad/monitor/impress', {'dev_info': self.dev_info(profile, True), 'ad_data': data('impress', start)})
        self.trackers(mat, 'monitorImpress')
        exposure = now()
        video(1, exposure)
        time.sleep(show)
        click_time = now()
        clickid = f'{impressid}_{click_time // 1000}_{secrets.randbelow(100):02d}'
        self.session.call('/ad/monitor/click', {'dev_info': self.dev_info(profile, False), 'ad_data': data('click', click_time, clickid)})
        self.trackers(mat, 'monitorClick')
        for action in ('12', '10'):
            self.session.call('/ad/monitor/conversion', {'dev_info': self.dev_info(profile, False), 'ad_data': data('conversion', now(), clickid), 'action_id': action, 'channel': 'music'})
        landing = mat.get('url') or ''
        if landing.startswith('orpheus://openurl?url='):
            self.external_get(unquote(landing.split('url=', 1)[1]))
        elif landing.startswith(('https://', 'http://')):
            self.external_get(landing)
        self.trackers(mat, 'monitorConversionList')
        remaining = dwell - (now() - click_time) / 1000
        if remaining > 0:
            time.sleep(remaining)
        video(2, now(), clickid)
        param = {'adPosition': 400002, 'appInfo': compact({'avatar': self.client.avatar, 'productName': '', 'pkgName': ''}), 'bizReportInfo': '', 'clickTime': click_time, 'contextInfo': compact(ctx), 'creativeType': mat.get('creativeType'), 'exposureTime': exposure, 'ext': compact({'preExtraInfo': pre_raw, 'bizReportInfo': ''}), 'extraRightsGainDuration': int(gro.get('extraRightsGainDuration') or 0), 'extraRightsGainMethod': int(gro.get('extraRightsGainMethod') or 0), 'extraRightsType': int(gro.get('extraRightsType') or 0), 'generalRightsInfo': mat['generalRightsInfo'] if isinstance(mat['generalRightsInfo'], str) else compact(gro), 'installed': 0, 'nextRightsGainDuration': int(gro.get('nextRightsGainDuration') or 0), 'playContinuously': False, 'preExtraInfo': pre_raw, 'reqUid': ctx['req_id'], 'rightsExtJson': rex_raw if isinstance(rex_raw, str) else compact(rex), 'rightsGainDuration': int(gro.get('rightsGainDuration') or 0), 'rightsGainMethod': int(gro.get('rightsGainMethod') or 4), 'rightsGainType': int(gro.get('rightsGainType') or 0), 'sniffTime': 0, 'source': offer['source'], 'userId': self.client.uid}
        if offer['source'] == 58:
            param['behaviorSeqNo'] = bound
        token = self.client.fresh_token()
        try:
            gain = self.session.call('/ad/listening/rights/gain', {'checkToken': token, 'reqParam': compact(param)})
        except ApiError:
            raise
        except TaskError:
            raise AdSettlementUnknown('翻倍结算结果未知，本轮不重新提交，只核验流水') from None
        gd = decode_object(gain.get('data'))
        if gd.get('gainFlag') is not True:
            raise TaskError('翻倍结算未确认发放奖励')
        self.gain_confirmed = True
        self.trace.extend(self.session.trace[trace_start:])
        if gd.get('rightsUpperLimit') is not True and gro.get('rightsUpperLimit') is not True:
            elements = decode_object(gro.get('showElement'))
            gain = dict(gain, material_success={key: elements[key] for key in ('gainSuccessPopup', 'gainSuccessSkipPopup')
                 if key in elements})
            if gd.get('needLink') is True:
                current = compact({'preRights': compact(decode_object(rex.get('preRights'))), 'behaviorSeqNo': bound})
                try:
                    gain['followup_response'] = self.client.request('/link/position/show/resource', {'positionCode': gd.get('linkPosition') or 'coin_center_bonus_reward', 'extJson': compact({'states': ad_popup_states(current, profile)})})
                except TaskError:
                    pass
                return gain
        return gain


def game_chance_param(material, source, user_id, exposure, click_time):
    '''Android 9.6.22 Lo30/i1.F2 -> ListeningRightRequestParams -> f3.'''

    gro = dict(decode_object(material.get('generalRightsInfo')))
    if gro.get('source') != source:
        raise TaskError('次数素材 source 不一致')
    ctx_raw = decode_object(material.get('extJson')).get('contextInfo')
    ctx = decode_object(ctx_raw)
    if not ctx.get('req_id'):
        raise TaskError('次数素材缺少请求标识')
    gro.pop('hasAnotherChance', None)
    gro['ignoreBackupUrl'] = int(gro.get('ignoreBackupUrl') or 0)
    show = gro.get('showElement')
    if isinstance(show, dict):
        show = dict(show)
        external = show.get('externalDisplay')
        if isinstance(external, dict):
            external = dict(external)
            external.pop('amount', None)
            external.pop('unit', None)
            show['externalDisplay'] = external
        gro['showElement'] = show
    sponsor = material.get('adSponsor') or {}
    download = material.get('extDownloadAppAdMaterial') or material.get('subActionInfo') or {}
    app = {'avatar': sponsor.get('avatar'), 'productName': download.get('productName'), 'pkgName': download.get('pkgName')}
    app = {key: value for key, value in app.items() if value is not None}
    param = {'reqUid': ctx['req_id'], 'exposureTime': int(exposure), 'userId': int(user_id), 'clickTime': int(click_time), 'extraRightsType': int(gro.get('extraRightsType') or 0), 'playContinuously': False, 'source': source, 'creativeType': int(material['creativeType']), 'rightsGainMethod': int(gro.get('rightsGainMethod') or 0), 'extraRightsGainMethod': int(gro.get('extraRightsGainMethod') or 0), 'extraRightsGainDuration': int(gro.get('extraRightsGainDuration') or 0), 'sniffTime': 0, 'rightsGainDuration': int(gro.get('rightsGainDuration') or 0), 'nextRightsGainDuration': int(gro.get('nextRightsGainDuration') or 0), 'rightsGainType': int(gro.get('rightsGainType') or 0), 'rightsExtJson': gro.get('rightsExtJson'), 'appInfo': compact(app), 'installed': 0, 'generalRightsInfo': compact(gro), 'contextInfo': ctx_raw if isinstance(ctx_raw, str) else compact(ctx), 'adPosition': 400002, 'ext': ''}
    return {key: value for key, value in param.items() if value is not None}

def chance_credit_confirmed(before, after, expected):
    keys = ('totalChance', 'usedChance', 'remainChance')
    if any((not isinstance(row, dict) or any((type(row.get(k)) is not int or row[k] < 0 for k in keys)) for row in (before, after))):
        return False
    return all((before[k] == after[k] for k in ('totalChance', 'usedChance'))) and after['remainChance'] - before['remainChance'] == expected

def game_chance_budget(state, max_draws=30):
    """Only buy enough chances for this run's remaining daily draw allowance."""

    keys = ('totalChance', 'usedChance', 'remainChance')
    if isinstance(state, dict):
        if any((type(state.get(key)) is not int or state[key] < 0 for key in keys)) or type(max_draws) is not int or max_draws <= 0:
            raise TaskError('抽奖计数缺失或异常，本轮停止，不领取新次数')
    daily_remaining = max(0, state['totalChance'] - state['usedChance'])
    target = min(daily_remaining, max_draws)
    return {'daily_remaining': daily_remaining, 'draw_target': target, 'needed': max(0, target - state['remainChance']), 'available': min(target, state['remainChance'])}

class ProtocolGameChanceDriver(ProtocolAdDriver):
    '''Fresh material only; verify +1/+3/+1 without drawing or replaying gain.'''

    def acquire(self, activity_id):
        source, right_type, expected = GAME_CHANCES[activity_id]
        chance = lambda: self.client.data('/middle/play/lottery/day/chance/get', {'playId': activity_id})
        before = chance()
        result = {'activity_id': activity_id, 'source': source, 'right_type': right_type, 'expected_delta': expected, 'before': before, 'gain_attempts': 0, 'credit_confirmed': False}
        self.session = AegisSession(self.client)
        self.session.bootstrap()
        profile = ad_device_profile(self.client)
        route = {'adPosition': '400002', 'resourceId': '0', 'isNeedGetRights': 'false', 'isShowEndToast': 'true', 'showRightsEndDialog': 'false', 'source': str(source)}
        adext = dict(profile, **route)
        result['material_polls'] = []
        for attempt in range(6):
            body = self.client.request('/ad/get', {'adextjson': compact(adext)}, params={'type_ids': '["400002_0"]'})
            mat = (body.get('ads') or {}).get('400002_0')
            gro = decode_object((mat or {}).get('generalRightsInfo'))
            result['material_polls'].append({'source': gro.get('source'), 'rightType': gro.get('rightType')})
            if gro.get('source') == source and gro.get('rightType') == right_type:
                break
            if body.get('noRetry') is True or attempt == 5:
                result['skipped'] = '没有下发匹配的次数权益素材'
                return result
            time.sleep(2)
            continue
        self.settle_material(mat, profile, source, result)
        result['after'] = chance()
        time.sleep(4)
        result['after_4s'] = chance()
        result['remain_delta'] = result['after_4s'].get('remainChance', 0) - before.get('remainChance', 0)
        result['credit_confirmed'] = chance_credit_confirmed(before, result['after_4s'], expected) and decode_object((result.get('gain') or {}).get('data')).get('gainFlag') is True
        result['trace'] = self.session.trace
        return result

    def settle_material(self, mat, profile, source, result):
        '''Settle one fresh native material; the caller verifies its business state.'''

        gro = decode_object(mat.get('generalRightsInfo'))
        ctx = decode_object(decode_object(mat.get('extJson')).get('contextInfo'))
        if not ctx.get('req_id'):
            raise TaskError('次数素材缺少请求标识')
        context_id = hashlib.sha256(str(ctx['req_id']).encode()).hexdigest()
        self.journal({'context_id': context_id, 'source': source})
        result['context_id'] = context_id
        show = float(mat.get('showTime') or 5)
        dwell = max(float(gro.get('clickStayTime') or 0) + float(gro.get('clickStayTimeExtend') or 0), float(gro.get('delayPopTime') or 0), 20)
        if not (0 <= show <= 600) or not (0 <= dwell <= 600):
            raise TaskError('次数素材时长超出可执行范围')
        now = lambda: int(time.time() * 1000)
        exposure = now()
        impressid = f"{profile['adReqId']}_{exposure // 1000}_{secrets.randbelow(100):02d}"
        data = lambda kind, stamp, click='': self.ad_data(mat, ctx, gro, source, impressid, click, stamp, kind)
        def video(stage, stamp, click=''):
            return self.session.call('/ad/monitor/incentive/video', {'dev_info': self.dev_info(profile, True), 'incentive_video': compact({'stageType': stage, 'playDuration': 0, 'videoDuration': int(show)}), 'ad_data': data('video' if stage == 1 else 'video2', stamp, click)})

        self.session.legacy('/ad/monitor/impress', {'dev_info': self.dev_info(profile, True), 'ad_data': data('impress', exposure)})
        self.trackers(mat, 'monitorImpress')
        video(1, now())
        time.sleep(show)
        click_time = now()
        clickid = f'{impressid}_{click_time // 1000}_{secrets.randbelow(100):02d}'
        self.session.call('/ad/monitor/click', {'dev_info': self.dev_info(profile, False), 'ad_data': data('click', click_time, clickid)})
        self.trackers(mat, 'monitorClick')
        for action in ('12', '10'):
            self.session.call('/ad/monitor/conversion', {'dev_info': self.dev_info(profile, False), 'ad_data': data('conversion', now(), clickid), 'action_id': action, 'channel': 'music'})
        landing = mat.get('url') or ''
        if landing.startswith('orpheus://openurl?url='):
            self.external_get(unquote(landing.split('url=', 1)[1]))
        elif landing.startswith(('https://', 'http://')):
            self.external_get(landing)
        self.trackers(mat, 'monitorConversionList')
        remaining = dwell - (now() - click_time) / 1000
        if remaining > 0:
            time.sleep(remaining)
        video(2, now(), clickid)
        param = game_chance_param(mat, source, self.client.uid, exposure, click_time)
        token = self.client.fresh_token()
        if any((k.lower() == 'x-anticheattoken' for headers in (self.session.headers, self.client.http.headers) for k in headers)):
            raise TaskError('次数结算请求头带有未经本链验证的 token')
        result['gain_attempts'] = 1
        try:
            result['gain'] = self.session.call('/ad/listening/rights/gain', {'reqParam': compact(param), 'checkToken': token})
        except TaskError as error:
            result['error'] = str(error)
        result['trace'] = self.session.trace
        return result


class ProtocolReserveDriver(ProtocolGameChanceDriver):
    """Reservation source=503 upgrades tomorrow's entitlement, not today's balance."""

    def upgrade(self, action_url):
        parsed = urlsplit(action_url or '')
        if (parsed.scheme, parsed.netloc, parsed.path) != ('orpheus', 'nm', '/motivationAd/show'):
            raise TaskError('预约翻倍入口格式异常')
        query = parse_qs(parsed.query)
        if query.get('source') != ['503']:
            raise TaskError('预约翻倍入口 source 不匹配')
        self.session = AegisSession(self.client)
        self.session.bootstrap()
        profile = ad_device_profile(self.client)
        route = {key: values[0] for key, values in query.items() if len(values) == 1}
        result = {'source': 503, 'right_type': 6, 'gain_attempts': 0}
        body = self.client.request('/ad/get', {'adextjson': compact(dict(profile, **route))}, params={'type_ids': '["400002_0"]'})
        mat = (body.get('ads') or {}).get('400002_0')
        gro = decode_object((mat or {}).get('generalRightsInfo'))
        if gro.get('source') != 503 or gro.get('rightType') != 6:
            result['skipped'] = '没有下发匹配的预约翻倍素材'
            return result
        today = datetime.now(timezone(timedelta(hours=8))).date().isoformat()
        self.journal({'context_id': hashlib.sha256(('reserve-upgrade:' + today).encode()).hexdigest(), 'source': 503})
        self.settle_material(mat, profile, 503, result)
        gain = result.get('gain')
        gd = decode_object((gain or {}).get('data'))
        if gd.get('gainFlag') is True and gd.get('rightsUpperLimit') is not True and gro.get('rightsUpperLimit') is not True:
            elements = decode_object(gro.get('showElement'))
            result['gain'] = dict(gain, material_success={key: elements[key] for key in ('gainSuccessPopup', 'gainSuccessSkipPopup')
                 if key in elements})
        return result


class AdRewardAudit:
    '''消费已有响应与流水快照；该类没有网络传输，也不构造广告事件。'''

    def __init__(self):
        self.completed_layer = -1
        self.contexts = {}
        self.consumed_contexts = set()
        self.receipt_ids = set()
        self.results = []

    def verify(self, event):
        if not isinstance(event, dict):
            raise TaskError('奖励事件必须是对象')
        layer = event.get('layer')
        if type(layer) is not int or layer != self.completed_layer + 1 or layer > MAX_AD_LAYERS:
            raise TaskError('奖励必须从基础奖励开始逐层核验')
        response = event.get('response')
        checked(response, '离线奖励响应')
        if layer and decode_object(response.get('data')).get('gainFlag') is not True:
            raise TaskError('广告本层未确认发放，不能进入下一层')
        amount = event.get('expected_amount')
        if type(amount) is not int or amount <= 0:
            raise TaskError('预期奖励必须为正整数')
        if layer:
            context_id = event.get('context_id')
            if not isinstance(context_id, str) or self.contexts.get(context_id) != layer:
                raise TaskError('缺少上一层下发的权益上下文')
        before, after = event.get('receipts_before'), event.get('receipts_after')
        labels = event.get('labels')
        if not (isinstance(before, list) and isinstance(after, list)):
            raise TaskError('缺少前后流水快照')
        if isinstance(labels, list) and labels:
            if not all((isinstance(x, str) and x for x in labels)):
                raise TaskError('缺少奖励类型')
        if any((not isinstance(row, dict) or 'id' not in row for row in before + after)):
            raise TaskError('流水必须包含合法记录标识')
        matches = matched_receipts(before, after, labels)
        matches = [row for row in matches
             if row['pointCost'] == amount
             if str(row['id']) not in self.receipt_ids]
        if len(matches) != 1:
            raise TaskError('本层奖励必须有唯一的对应新增流水')
        if layer:
            del self.contexts[context_id]
            self.consumed_contexts.add(context_id)
        self.receipt_ids.add(str(matches[0]['id']))
        self.completed_layer = layer
        row = {'layer': layer, 'status': '离线样本到账证据一致', 'amount': amount, 'receipt_id': matches[0]['id'], 'next_offers': []}
        if layer < MAX_AD_LAYERS:
            row['next_offers'] = extract_ad_followups(response, layer + 1)
            row['next_offers'] = [offer for offer in row['next_offers']
                 if offer['context_id'] not in self.contexts
                 if offer['context_id'] not in self.consumed_contexts]
            self.contexts.update(((offer['context_id'], offer['layer']) for offer in row['next_offers']))
        self.results.append(row)
        return row


def audit_ad_file(path):
    if path.stat().st_size > 4194304:
        raise TaskError('离线输入超过 4MB')
    document = json.loads(path.read_text(encoding='utf-8-sig'))
    if isinstance(document, dict) and isinstance(document.get('events'), list):
        audit = AdRewardAudit()
        for event in document['events']:
            audit.verify(event)
        return {'mode': 'offline_ad_chain', 'network_requests': 0, 'complete_two_ad_layers': audit.completed_layer >= 2, 'completed_ad_layers': max(0, audit.completed_layer), 'results': audit.results}
    if isinstance(document, dict) and 'body' in document:
        document = document['body']
    return {'mode': 'offline_ad_offers', 'network_requests': 0, 'complete_two_ad_layers': False, 'offers': extract_ad_followups(document)}

class Runner:
    def __init__(self, client, options, account, ad_driver=None):
        self.client, self.options, self.account = client, options, account
        self.results, self.claimed, self.credited_ids = [], set(), set()
        self.pending = []
        self.ad_attempted = set()
        self.log_lock = threading.Lock()
        self.ad_driver = ad_driver or ProtocolAdDriver(client, getattr(options, 'ad_timeout', 30))

    def log(self, name, status, detail='', **extra):
        row = {'task': name, 'status': status, 'detail': detail, **extra}
        if status == '到账':
            row.setdefault('reward_kind', 'bonus' if name in GAME_STAGE_LABELS else 'base')
        with self.log_lock:
            self.results.append(row)
            self.print_result(row)
        return row

    def print_result(self, row):
        if row['status'] == '协议执行' and not getattr(self.options, 'verbose', False):
            return
        name, status = row['task'], row['status']
        amount = row.get('earned', 0)
        if status == '到账':
            kind = '阶梯奖励' if name in GAME_STAGE_LABELS else '翻倍' if row.get('reward_kind') == 'bonus' else '基础'
            symbol = '  ↳' if row.get('reward_kind') == 'bonus' else '✓'
            text = f'{symbol} {name}：{kind} +{amount} 云贝'
        else:
            symbol = '!' if status in ('失败', '待核验') else '·'
            text = f"{symbol} {name}：{row.get('detail') or status}"
        print(text, flush=True)

    def reward(self, name, action, labels, *, ad_response=None, bonus_factory=None, settlement_timeout=None, no_reward_if=None):
        context_factory = getattr(self.client, 'task_bonus_context', None)
        if bonus_factory is None and getattr(self.options, 'ad_layers', 0) and callable(context_factory):
            try:
                sequence = context_factory()
                if isinstance(sequence, str) and sequence:
                    bonus_factory = lambda amount, sequence=sequence: self.client.bonus_offer(amount, sequence)
            except TaskError:
                pass
        before = self.client.receipts()
        error, body = None, None
        try:
            body = action()
        except TaskError as exc:
            error = str(exc)
        if error is None and callable(no_reward_if) and no_reward_if(body):
            return self.log(name, '未中奖', '本次抽奖返回空奖品列表')
        if isinstance(body, dict) and isinstance(body.get('data'), dict):
            data = body['data']
            if data.get('sign') is False and data.get('yunbeiNum') == 0:
                return self.log(name, '跳过', '服务端未发放签到奖励')
        found = []
        deadline = time.monotonic() + settlement_timeout if settlement_timeout is not None else None
        for delay in (1, 2, 3):
            time.sleep(delay)
            found = matched_receipts(before, self.client.receipts(), labels)
            found = [row for row in found
                 if str(row['id']) not in self.credited_ids
                 if row.get('fixed') not in GAME_STAGE_LABELS]
            if found:
                break
        if not found and deadline is not None:
            while time.monotonic() < deadline:
                time.sleep(min(3, max(0, deadline - time.monotonic())))
                found = matched_receipts(before, self.client.receipts(), labels)
                found = [row for row in found
                     if str(row['id']) not in self.credited_ids
                     if row.get('fixed') not in GAME_STAGE_LABELS]
                if found:
                    break
        if found:
            self.credited_ids.update((str(row['id']) for row in found))
            amount = sum((row['pointCost'] for row in found))
            result = self.log(name, '到账', f'+{amount} 云贝', earned=amount, receipts=found)
            self.after_reward(name, body, amount, ad_response, bonus_factory)
            return result
        if error:
            return self.log(name, '失败', error)
        if isinstance(body, dict) and body.get('data') is False:
            return self.log(name, '跳过', '服务端未发放新奖励')
        code = body.get('code') if isinstance(body, dict) else None
        result = self.log(name, '待核验', f'响应 code={code}，暂未发现对应新增流水')
        continuation = lambda amount: self.after_reward(name, body, amount, ad_response, bonus_factory)
        self.pending.append((result, before, labels, continuation, None))
        return result

    def after_reward(self, name, body, amount, ad_response=None, bonus_factory=None):
        if not getattr(self.options, 'ad_layers', 0):
            return
        offers = extract_ad_followups(body, include_context=True)
        if not offers:
            offers = extract_ad_followups(ad_response, include_context=True)
        if not offers:
            if bonus_factory:
                try:
                    offers = extract_ad_followups(bonus_factory(amount), include_context=True)
                except TaskError as error:
                    self.log(name + '翻倍', '失败', str(error))
        if not offers:
            self.log(name + '翻倍', '跳过', '本次服务端未下发可用的翻倍入口')
        if offers:
            try:
                self.double_rewards(name, offers)
            except TaskError as error:
                self.log(name + '翻倍', '失败', str(error))

    def double_rewards(self, name, offers, layer=1, *, limit=None, task_name=None):
        limit = getattr(self.options, 'ad_layers', 0) if limit is None else limit
        if layer > limit:
            return
        offers = [offer for offer in offers if offer['context_id'] not in self.ad_attempted]
        if not offers:
            return
        task = task_name or f'{name}第{layer}层翻倍'
        if len(offers) != 1:
            self.log(task, '待核验', '存在多个不同权益入口，本轮不自动选择')
            return
        offer = offers[0]
        before = self.client.receipts()
        self.ad_attempted.add(offer['context_id'])
        result = self.log(task, '协议执行', '按本次素材提交广告协议并核验新增流水', ad_layer=layer, offer=public_ad_offer(offer), parent_task=name, reward_kind='base' if offer['source'] == 58 else 'bonus')
        response = None
        try:
            response = self.ad_driver.execute(offer)
        except AdSettlementUnknown as error:
            result['detail'] = str(error)
        except TaskError as error:
            result.update(status='失败', detail=str(error))
            self.print_result(result)
        amount = self.ad_driver.expected
        amounts = (amount,) if type(amount) is int else amount
        if isinstance(amounts, (tuple, list)) and amounts:
            if any((type(value) is not int or value <= 0 for value in amounts)):
                result.update(status='待核验', detail='本层没有可核验的素材权益金额')
                self.print_result(result)
                return
        if isinstance(getattr(self.ad_driver, 'quote', None), dict):
            result['reward_quote'] = self.ad_driver.quote
        result['gain_confirmed'] = bool(response and decode_object(response.get('data')).get('gainFlag') is True)
        labels = '翻倍', '加倍', '广告', name.replace('领奖', '')
        if offer['source'] == 58:
            labels += ('看视频', '阶梯')
        if offer['source'] == 520:
            labels += ('多看一个视频额外得',)
        deadline = time.monotonic() + self.ad_driver.timeout
        def continue_chain(_amount):
            if layer >= limit:
                result['continuation'] = '已达本轮设置的续领层数上限'
                return
            if response is None:
                result['continuation'] = '未取得本层结算响应，未执行下一层'
                return
            if decode_object(response.get('data')).get('gainFlag') is not True:
                result['continuation'] = '本层结算没有确认奖励，未执行下一层'
                return
            next_offers = extract_ad_followups(response, layer + 1, include_context=True)
            if not next_offers:
                result['continuation'] = '本层结算未下发可继续的新权益'
            self.double_rewards(name, next_offers, layer + 1, limit=limit)

        while time.monotonic() < deadline:
            time.sleep(3)
            found = self.find_credit(before, self.client.receipts(), labels, amount)
            if found:
                self.record_credit(result, found)
                continue_chain(amount)
                return result
        result.update(status='待核验', detail='暂未发现对应新增流水，本轮不重复提交翻倍结算')
        self.print_result(result)
        self.pending.append((result, before, labels, continue_chain, amount))
        return result

    def video(self):
        maximum = getattr(self.options, 'video_stages', 15)
        if not maximum:
            return self.log('看视频赚云贝', '跳过', 'video-stages=0')
        def completed(current):
            index, total = current.get('currentIndex'), current.get('totalStage')
            return type(index) is int and type(total) is int and total > 0 and index >= total

        stage = self.client.data('/ad/listening/new/yunbei/homepage/stage/info')
        for _ in range(maximum):
            index, amount = stage.get('currentIndex'), stage.get('currentAmount')
            if type(index) is not int or index < 0 or type(amount) is not int or amount < 0:
                raise TaskError('视频阶梯状态异常')
            if completed(stage):
                return self.log('看视频赚云贝', '跳过', f"今日已完成 {stage['totalStage']} 阶视频奖励")
            offers = extract_ad_followups(stage, include_context=True)
            if not amount or not offers:
                return self.log('看视频赚云贝', '跳过', '服务端没有可领取的视频阶梯')
            if len(offers) != 1 or offers[0]['source'] != 58:
                raise TaskError('视频阶梯未返回唯一的 source=58 权益')
            if offers[0]['context_id'] in self.ad_attempted:
                return self.log('看视频赚云贝', '待核验', '服务端重复返回已执行权益，停止续领')
            result = self.double_rewards('看视频赚云贝', offers, limit=1, task_name=f'看视频赚云贝第{index + 1}阶')
            if not result or result['status'] != '到账' or not result.get('gain_confirmed'):
                return
            result['stage_before'] = {k: stage.get(k) for k in ('currentIndex', 'currentAmount', 'totalStage')}
            stage = self.client.data('/ad/listening/new/yunbei/homepage/stage/info')
            result['stage_after'] = {k: stage.get(k) for k in ('currentIndex', 'currentAmount', 'totalStage')}
            if type(stage.get('currentIndex')) is not int or stage['currentIndex'] <= index:
                self.log('看视频赚云贝阶梯推进', '待核验', '本阶已到账，但服务端阶数未推进，停止本轮')
                return
            if not completed(stage):
                continue
            return self.log('看视频赚云贝', '跳过', f"今日已完成 {stage['totalStage']} 阶视频奖励")
        if stage.get('currentAmount'):
            self.log('看视频赚云贝', '跳过', '已达本轮 video-stages 上限，剩余阶梯留待下轮')

    def find_credit(self, before, after, labels, expected=None):
        found = [row for row in matched_receipts(before, after, labels)
             if str(row['id']) not in self.credited_ids]
        if expected is not None:
            amounts = (expected,) if type(expected) is int else expected
            found = [row for row in found if row['pointCost'] in amounts]
            if len(found) != 1:
                return []
        return found

    def record_credit(self, result, found):
        self.credited_ids.update((str(row['id']) for row in found))
        amount = sum((row['pointCost'] for row in found))
        result.update(status='到账', earned=amount, receipts=found, detail=f'+{amount} 云贝')
        result.setdefault('reward_kind', 'base')
        self.print_result(result)
        return amount

    def reconcile_pending(self):
        if not self.pending:
            return
        after = self.client.receipts()
        pending, self.pending = self.pending, []
        for result, before, labels, continuation, expected in pending:
            found = self.find_credit(before, after, labels, expected)
            if expected is None:
                found = [row for row in found if row.get('fixed') not in GAME_STAGE_LABELS]
            if not found:
                self.pending.append((result, before, labels, continuation, expected))
                continue
            amount = self.record_credit(result, found)
            continuation(amount)

    def claim(self, task_id=None):
        rows = self.client.tasks()
        count = 0
        for row in rows:
            if row.get('taskId') in EXCLUDED_TASK_IDS:
                continue
            if task_id is not None:
                if row['taskId'] != task_id:
                    continue
            form = claim_form(row)
            if not form or form['userTaskId'] in self.claimed:
                continue
            self.claimed.add(form['userTaskId'])
            sequence = None
            if getattr(self.options, 'ad_layers', 0):
                try:
                    sequence = self.client.task_bonus_context()
                except TaskError:
                    self.log(row['taskName'] + '翻倍入口', '跳过', '未取得本次任务权益序列')
            labels = {3809301: ('关注',), 3804300: ('红心',), 6718451: ('听推送', '小众'), 3801300: ('听音乐', '听歌')}
            self.reward(row['taskName'] + '领奖', (lambda form=form: self.client.request('/usertool/task/point/receive', form)), labels.get(row['taskId'], (row['taskName'],)), ad_response=row, bonus_factory=(lambda amount, sequence=sequence: self.client.bonus_offer(amount, sequence)) if sequence else None)
            count += 1
        if not count:
            if task_id is None:
                self.log('任务领奖', '跳过', '没有新的可领取实例')

    def sign(self):
        calendar = self.client.data('/pointmall/sign/calendar')
        stamp = calendar.get('curTimeStamp')
        if type(stamp) is int:
            day = datetime.fromtimestamp(stamp / 1000, timezone(timedelta(hours=8))).day
            signs = calendar.get('signStr') or ''
            if len(signs) >= day and signs[day - 1] == '1':
                return self.log('签到', '跳过', '今日已签到')
        session = AegisSession(self.client)
        self.reward('签到', (lambda: session.call('/pointmall/user/sign', {})), ('签到',))

    def chest(self):
        data = self.client.data('/new/yunbei/treasure/chest/detail/info')
        if data.get('limit') or not data.get('countdownEnded') or not data.get('reqUid'):
            return self.log('宝箱', '跳过', '未到领取时间或已达上限')
        self.reward('宝箱', (lambda: self.client.request('/new/yunbei/treasure/chest/receive', {'reqUid': data['reqUid']})), ('宝箱',), ad_response=data)

    def reserve(self):
        data = self.client.data('/new/yunbei/activity/reserve/info')
        if data.get('type') == 'PREV_BOOKED_UNCLAIMED':
            if not data.get('reqId'):
                return self.log('预约奖励', '待核验', '可领奖状态缺少 reqId')
            received = {}
            def receive():
                received['body'] = self.client.request('/new/yunbei/activity/reserve/reward/receive', {'reqId': data['reqId']})
                return received['body']

            self.reward('预约奖励', receive, ('预约',), ad_response=data, bonus_factory=(lambda amount: self.client.bonus_offer(amount, decode_object((received.get('body') or {}).get('data')).get('behaviorSeqNo'), source=504)))
            data = self.client.data('/new/yunbei/activity/reserve/info')
        state = data.get('type')
        if state in ('PREV_CLAIMED_BOOKED', 'NO_PREV_BOOKED'):
            self.log('预约领云贝', '跳过', '今天已预约，明天领取')
            return self.reserve_upgrade(data)
        if state not in ('PREV_CLAIMED_NO_BOOKED', 'NO_PREV_NO_BOOK'):
            return self.log('预约领云贝', '跳过', f'当前预约状态 {state} 不可预约')
        if not data.get('reqId'):
            return self.log('预约领云贝', '待核验', '预约状态缺少 reqId')
        error = None
        booked = {}
        try:
            booked = self.client.request('/new/yunbei/activity/reserve/booked', {'reqId': data['reqId']})
        except TaskError as exc:
            error = str(exc)
        after = self.client.data('/new/yunbei/activity/reserve/info')
        if after.get('type') in ('PREV_CLAIMED_BOOKED', 'NO_PREV_BOOKED'):
            self.log('预约领云贝', '已预约', '今天预约成功，明天领取', state_before=state, state_after=after['type'], tomorrow_amount=after.get('currentAmount'))
            return self.reserve_upgrade(after, decode_object(booked.get('data')).get('actionUrl'))
        return self.log('预约领云贝', '待核验', error or '提交后尚未确认预约状态', state_before=state, state_after=after.get('type'))

    def reserve_upgrade(self, data, action_url=None):
        if not getattr(self.options, 'ad_layers', 0):
            return
        if type(data.get('preAmount')) is int and data['preAmount'] > 0:
            return self.log('预约明日奖励升级', '跳过', '本次预约已升级', tomorrow_amount=data.get('currentAmount'))
        amount = data.get('currentAmount')
        if type(amount) is not int or amount <= 0:
            return self.log('预约明日奖励升级', '待核验', '没有可核验的预约基础金额')
        action_url = action_url or 'orpheus://nm/motivationAd/show?adPosition=400002&source=503&resourceId=0&showRightsEndDialog=false&isNeedGetRights=false&isShowEndToast=false&isNeedResume=false'
        result = self.log('预约明日奖励升级', '协议执行', '执行预约广告并核验明日可领金额')
        try:
            response = ProtocolReserveDriver(self.client, getattr(self.options, 'ad_timeout', 30)).upgrade(action_url)
        except TaskError as error:
            result.update(status='待核验', detail=str(error))
            self.print_result(result)
            return result
        after = self.client.data('/new/yunbei/activity/reserve/info')
        result.update(tomorrow_before=amount, tomorrow_after=after.get('currentAmount'), gain_attempts=response.get('gain_attempts', 0))
        if response.get('skipped'):
            result.update(status='跳过', detail=response['skipped'])
            self.print_result(result)
            return result
        gain = response.get('gain') or {}
        gd = decode_object(gain.get('data'))
        upgraded = after.get('type') in ('PREV_CLAIMED_BOOKED', 'NO_PREV_BOOKED') and type(after.get('preAmount')) is int and after['preAmount'] == amount and type(after.get('currentAmount')) is int and after['currentAmount'] > amount
        if not upgraded or gd.get('gainFlag') is not True:
            result.update(status='待核验', detail=response.get('error') or '预约升级尚未同时通过结算与状态核验')
            self.print_result(result)
            return result
        result.update(status='已提升', detail=f"明日可领 {amount} → {after['currentAmount']} 云贝")
        self.print_result(result)
        offers = extract_ad_followups(gain, layer=2, include_context=True)
        if offers:
            self.double_rewards('预约额外奖励', offers, layer=2)
        return result

    def task_pending(self, task_id):
        row = next((r for r in self.client.tasks() if r['taskId'] == task_id), None)
        if row is None:
            return False
        if row.get('completed') or row.get('status') == 100:
            self.claim(task_id)
            return False
        return row.get('status') in (0, 10)

    def liked_ids(self):
        body = self.client.request('/song/like/get')
        if not isinstance(body.get('ids'), list):
            raise TaskError('无法确认原始红心列表')
        return set(body['ids'])

    def like(self):
        if not self.task_pending(3804300):
            return self.log('红心歌曲', '跳过', '任务已完成或未开放')
        original = self.liked_ids()
        recommendations = self.client.data('/ad/power/yunbei/distribution/recommend/song', {'offset': 0, 'limit': 3})
        candidates = [row['songId'] for row in recommendations]
        candidates.extend((5264842, 347230, 536623304))
        for candidate in dict.fromkeys(candidates):
            if candidate in original:
                continue
            detail = self.client.request('/song/detail', params={'ids': compact([candidate])})
            if not detail.get('songs'):
                continue
            body = self.client.request('/song/like', {'trackId': candidate, 'like': 'true', 'time': '3'}, strict=False)
            if body.get('code') == 401:
                continue
            checked(body, '/song/like')
            try:
                self.wait_task(3804300)
                self.claim(3804300)
            finally:
                self.client.request('/song/like', {'trackId': candidate, 'like': 'false', 'time': '3'})
                if not self.wait_state((lambda: candidate not in self.liked_ids())):
                    raise TaskError('红心状态恢复待核验')
            return
        raise TaskError('没有可用的未收藏歌曲')

    def artist_ids(self):
        result = set()
        for offset in range(0, 5000, 500):
            body = self.client.request('/artist/sublist', params={'offset': offset, 'limit': 500})
            rows = body.get('data')
            if not isinstance(rows, list):
                raise TaskError('无法确认原始关注列表')
            result.update((row['id'] for row in rows))
            if body.get('hasMore') is False or len(rows) < 500:
                return result
        raise TaskError('关注列表过大，跳过自动修改')

    def follow(self):
        if not self.task_pending(3809301):
            return self.log('关注歌手', '跳过', '任务已完成或未开放')
        original = self.artist_ids()
        candidate = next((aid for aid in (190241, 96242, 166981, 2929453) if aid not in original), None)
        if candidate is None:
            return self.log('关注歌手', '跳过', '候选歌手已全部关注')
        try:
            self.client.request('/artist/sub', {'artistId': candidate, 'op': '1'})
            self.wait_task(3809301)
            self.claim(3809301)
        finally:
            self.client.request('/artist/unsub', {'artistIds': compact([candidate])})
            if not self.wait_state((lambda: candidate not in self.artist_ids())):
                raise TaskError('取消关注状态恢复待核验')

    def member(self):
        task_id = 6758460
        if not self.task_pending(task_id):
            return self.log('浏览会员中心', '跳过', '任务已完成或未开放')
        row = next((r for r in self.client.tasks() if r['taskId'] == task_id), None)
        if not row or row.get('actionType') != 666:
            raise TaskError('会员中心任务契约发生变化')
        page = row.get('link') or ''
        url = urlsplit(page)
        if url.scheme != 'https' or url.netloc != 'music.163.com' or url.path != '/g/vip-portal':
            raise TaskError('会员中心入口不是当前已验证路径')
        try:
            response = self.client.http.get(page, timeout=(10, 20), allow_redirects=False)
            response.raise_for_status()
        except requests.RequestException:
            raise TaskError('会员中心页面访问失败，未上报完成') from None
        time.sleep(20)
        token = self.client.fresh_token()
        session = AegisSession(self.client)
        session.headers.update({'X-antiCheatToken': token, 'cm_no_encrypt_native_tag_20220105': 'false'})
        session.call('/yunbei/click/task', {'taskId': task_id, 'type': 'feizhu', 'subAction': row.get('subAction') or '', 'checkToken': token})
        self.wait_task(task_id)
        self.claim(task_id)

    @staticmethod
    def wait_state(predicate):
        for delay in (1, 2, 3, 4):
            time.sleep(delay)
            if predicate():
                return True
        return False

    def wait_task(self, task_id):
        ready = self.wait_state((lambda: any((row['taskId'] == task_id and row.get('completed') for row in self.client.tasks()))))
        if not ready:
            raise TaskError('任务进度尚未完成，本轮不重复提交动作')

    def rain(self):
        for _ in range(self.options.rain_rounds):
            info = self.client.data('/ad/listening/coin/center/red/packet/info', {'userId': -1})
            if not (info.get('hasChance') and info.get('remainingChance')):
                return self.log('红包雨', '跳过', '当前场次没有机会')
            if not any((r.get('rank') == 1 for r in info.get('coinRank', []))):
                raise TaskError('红包雨档位发生变化')
            self.reward('红包雨', (lambda: self.rain_once(info['currentActivity'])), ('红包雨',))

    def rain_once(self, activity_id):
        play = self.client.request('/ad/listening/coin/center/red/packet/play', {'userId': -1, 'activityId': activity_id})
        data = play.get('data')
        req_id = data.get('reqId') if isinstance(data, dict) else data
        if not isinstance(req_id, str) or not req_id:
            raise TaskError('红包雨未返回本轮 reqId')
        return self.client.request('/ad/right/direct/gain/form', {'reqUid': req_id, 'userId': -1, 'source': 93, 'rightType': 6, 'bizParams': compact({'rank': 1})})

    def chances(self):
        if not hasattr(self, 'game_receipts_before'):
            self.game_receipts_before = self.client.receipts()
        def acquire_game(config, client):
            name, activity_id, *_ = config
            max_draws = getattr(self.options, 'max_draws', 30)
            try:
                state = client.data('/middle/play/lottery/day/chance/get', {'playId': activity_id})
                budget = game_chance_budget(state, max_draws)
            except TaskError as error:
                self.log(name + '领次数', '失败', str(error))
                return
            if not budget['daily_remaining']:
                self.log(name + '领次数', '跳过', f"今日抽奖额度已用完（{state['usedChance']}/{state['totalChance']}）")
                return
            if not budget['needed']:
                self.log(name + '领次数', '跳过', f"已有 {state['remainChance']} 次，足够本轮 {budget['draw_target']} 抽")
                return
            increment = GAME_CHANCES[activity_id][2]
            rounds = (budget['needed'] + increment - 1) // increment
            configured_rounds = getattr(self.options, 'chance_rounds', None)
            if configured_rounds is not None:
                rounds = min(rounds, max(0, configured_rounds))
            if not rounds:
                self.log(name + '领次数', '跳过', '本轮设置为不获取新次数')
                return
            driver = ProtocolGameChanceDriver(client)
            for index in range(rounds):
                try:
                    if index:
                        state = client.data('/middle/play/lottery/day/chance/get', {'playId': activity_id})
                        if not game_chance_budget(state, max_draws)['needed']:
                            return
                    result = driver.acquire(activity_id)
                except TaskError as error:
                    self.log(name + '领次数', '失败', str(error))
                    return
                if result.get('skipped'):
                    self.log(name + '领次数', '跳过', result['skipped'], chance=result)
                    return
                if not result['credit_confirmed']:
                    self.log(name + '领次数', '失败', result.get('error') or '新增次数未核验', chance=result)
                    return
                self.log(name + '领次数', '次数到账', f"第 {index + 1}/{rounds} 轮 +{result['remain_delta']} 次", chance=result)

        if not getattr(self.options, 'chance_parallel', False):
            for config in ACTIVITIES:
                acquire_game(config, self.client)
            return
        def independent(config):
            client = Client(self.client.http.headers['Cookie'])
            try:
                if client.identity() != self.client.uid:
                    raise TaskError('并行客户端账号不一致')
                acquire_game(config, client)
            except TaskError as error:
                self.log(config[0] + '领次数', '失败', str(error))
            finally:
                client.http.close()

        with ThreadPoolExecutor(max_workers=len(ACTIVITIES)) as executor:
            jobs = [executor.submit(independent, config) for config in ACTIVITIES]
            for job in jobs:
                job.result()

    def lottery(self):
        if not hasattr(self, 'game_receipts_before'):
            self.game_receipts_before = self.client.receipts()
        for config in ACTIVITIES:
            name, activity_id, _, _, label = config
            max_draws = getattr(self.options, 'max_draws', 30)
            for index in range(max_draws):
                before = self.client.data('/middle/play/lottery/day/chance/get', {'playId': activity_id})
                try:
                    budget = game_chance_budget(before, max_draws - index)
                except TaskError as error:
                    self.log(name, '失败', str(error))
                    break
                if not budget['daily_remaining']:
                    self.log(name, '跳过', f"今日抽奖额度已用完（{before['usedChance']}/{before['totalChance']}）")
                    break
                if not budget['available']:
                    self.log(name, '跳过', '没有剩余抽奖次数')
                    break
                def no_prize(body):
                    data = body.get('data') if isinstance(body, dict) else None
                    return isinstance(data, dict) and isinstance(data.get('idempotentId'), str) and bool(data['idempotentId']) and data.get('drawPrizeInfoList') == []

                result = self.reward(f'{name}第{index + 1}抽', (lambda: self.draw(config)), (label,), no_reward_if=no_prize)
                after = self.client.data('/middle/play/lottery/day/chance/get', {'playId': activity_id})
                self.reconcile_pending()
                self.reconcile_game_stages()
                result['chance_before'] = before
                result['chance_after'] = after
                result['draw'] = getattr(self, 'last_draw', {})
                result['counter_confirmed'] = isinstance(after, dict) and all((type(after.get(key)) is int for key in ('totalChance', 'usedChance', 'remainChance'))) and after['totalChance'] == before['totalChance'] and after['usedChance'] == before['usedChance'] + 1 and after['remainChance'] == before['remainChance'] - 1
                if result['status'] in ('到账', '未中奖'):
                    if result['counter_confirmed']:
                        continue
                break
            continue

    def reconcile_game_stages(self):
        baseline = getattr(self, 'game_receipts_before', None)
        if baseline is None:
            return
        prior = {str(row['id']) for row in baseline}
        labels = {'刮刮乐阶梯奖励', '扭蛋抽大奖阶梯奖励', '翻卡送好礼阶梯奖励'}
        for row in self.client.receipts():
            identity = str(row.get('id'))
            if identity not in prior:
                if identity in self.credited_ids or row.get('fixed') not in labels:
                    continue
                if type(row.get('pointCost')) is not int or row['pointCost'] <= 0:
                    continue
                self.credited_ids.add(identity)
                self.log(row['fixed'], '到账', f"+{row['pointCost']} 云贝（自动发放）", earned=row['pointCost'], receipts=[row])

    def draw(self, config):
        _, activity_id, site, source, _ = config
        self.last_draw = {}
        token = self.client.fresh_token()
        body = self.client.request('/middle/play/do/lottery', {'drawCount': 1, 'ext': compact({'AD_COIN_CENTER_SOURCE': {'sourceCode': source}}), 'activityId': activity_id, 'checkToken': token}, headers={'X-antiCheatToken': token, 'X-MUSIC-LOC-SITE': '300_y.music.163.com/g/yida/' + site, 'cm_no_encrypt_native_tag_20220105': 'false', 'Referer': 'https://y.music.163.com/'})
        data = body.get('data') or {}
        prizes = []
        for item in data.get('drawPrizeInfoList') or []:
            detail = (data.get('prizeDetailInfoMap') or {}).get(str(item.get('prizeTableId'))) or {}
            prizes.append({'name': detail.get('prizeName'), 'count': item.get('winCount'), 'prizeTableId': item.get('prizeTableId')})
        self.last_draw = {'idempotentId': data.get('idempotentId'), 'prizes': prizes}
        return body

    def listen(self):
        if self.options.listen_count == 0:
            return self.log('探索小众歌曲', '跳过', 'listen-count=0')
        if getattr(self.options, 'listen_mode', 'protocol') == 'audio' and os.name != 'nt':
            try:
                import miniaudio
            except ImportError:
                return self.log('探索小众歌曲', '跳过', '缺少 miniaudio，需真实播放设备')
        for _ in range(self.options.listen_count):
            status = self.client.data('/ad/power/yunbei/distribution/list')
            count, amount = status.get('times'), status.get('singleAmount')
            if type(count) is not int or type(amount) is not int or not (0 < amount <= 500):
                raise TaskError('听歌任务参数异常')
            if count >= 10:
                return self.log('探索小众歌曲', '跳过', '今日已完成 10 首')
            songs = self.client.data('/ad/power/yunbei/distribution/recommend/song', {'offset': count, 'limit': 1})
            if not songs:
                raise TaskError('没有推荐歌曲')
            result = self.listen_one(songs[0], amount)
            after = self.client.data('/ad/power/yunbei/distribution/list')
            if after.get('times', 0) <= count:
                self.log('探索小众歌曲', '待核验', '计数尚未增加，停止本轮听歌')
                break
            if result['status'] == '到账':
                continue
            break
        self.claim(6718451)

    def listen_one(self, song, amount):
        streams = self.client.player_url(song['songId'])
        stream = next((r for r in streams if r.get('id') == song['songId']), {})
        if not stream.get('url') or stream.get('freeTrialInfo') or stream.get('code') != 200:
            raise TaskError('推荐歌曲无完整可播放音频')
        mode = getattr(self.options, 'listen_mode', 'protocol')
        print(f"[{self.account}] 探索小众歌曲：{mode}，{song.get('songName', '推荐歌曲')}，约 31 秒", flush=True)
        with tempfile.TemporaryDirectory(prefix='ncm_audio_') as directory:
            path = Path(directory) / 'song.mp3'
            download_audio(stream['url'], path)
            if mode == 'audio':
                play_audio(path, int(song.get('songChorusStartTime') or 0))
            else:
                time.sleep(31)
        def create():
            return AegisSession(self.client).call('/ad/power/yunbei/distribution/create', {'yunbeiAmount': amount})

        result = self.reward('探索小众歌曲', create, ('听推送', '小众'), settlement_timeout=getattr(self.options, 'listen_timeout', 90))
        if result['status'] == '失败':
            raise TaskError('听歌领取失败，停止后续歌曲')
        return result


def media_url_allowed(url):
    parsed = urlsplit(url)
    host = parsed.hostname or ''
    return parsed.scheme in ('http', 'https') and not parsed.username and parsed.port in (None, 80, 443) and any((host == suffix or host.endswith('.' + suffix) for suffix in ('music.126.net', 'music.163.com', 'music.126.com')))

def download_audio(url, path):
    for _ in range(4):
        if not media_url_allowed(url):
            raise TaskError('音频地址不是预期音乐 CDN')
        with requests.get(url, stream=True, timeout=(10, 30), allow_redirects=False) as response:
            if response.status_code in (301, 302, 303, 307, 308):
                from urllib.parse import urljoin
                url = urljoin(url, response.headers['Location'])
            else:
                response.raise_for_status()
                size = 0
                with path.open('wb') as target:
                    for chunk in response.iter_content(65536):
                        size += len(chunk)
                        if size > 25000000:
                            raise TaskError('音频文件超过 25MB')
                        target.write(chunk)
                return
    raise TaskError('音频重定向过多')

def play_audio(path, start_ms):
    if os.name != 'nt':
        return play_miniaudio(path, start_ms)
    api = ctypes.windll.winmm
    api.mciSendStringW.argtypes = [ctypes.c_wchar_p, ctypes.c_wchar_p, ctypes.c_uint, ctypes.c_void_p]
    api.mciSendStringW.restype = ctypes.c_uint
    alias = 'ncm_' + secrets.token_hex(4)
    def mci(command):
        buffer = ctypes.create_unicode_buffer(512)
        error = api.mciSendStringW(command, buffer, 512, None)
        if error:
            raise TaskError(f'系统音频播放失败：MCI {error}')
        return buffer.value

    mci(f'open "{path.resolve()}" type mpegvideo alias {alias}')
    try:
        mci(f'set {alias} time format milliseconds')
        if start_ms < 0 or start_ms + 32000 > int(mci(f'status {alias} length')):
            raise TaskError('音频有效时长不足')
        mci(f'seek {alias} to {start_ms}')
        mci(f'play {alias}')
        started = time.monotonic()
        while time.monotonic() - started < 40:
            position = int(mci(f'status {alias} position'))
            if mci(f'status {alias} mode') != 'playing':
                raise TaskError('音频播放被中断')
            if position - start_ms >= 31000 and time.monotonic() - started >= 31:
                return
            time.sleep(1)
        raise TaskError('音频播放进度不足')
    finally:
        api.mciSendStringW(f'close {alias}', None, 0, None)

def play_miniaudio(path, start_ms):
    import miniaudio
    audio = miniaudio.decode_file(str(path), output_format=miniaudio.SampleFormat.SIGNED16, nchannels=2, sample_rate=44100)
    start = int(start_ms * 44100 / 1000) * 2
    frames = 1411200
    samples = audio.samples[start:start + frames * 2]
    if len(samples) != frames * 2:
        raise TaskError('音频有效时长不足')
    progress = {'frames': 0}
    def playback():
        needed = yield b''
        while progress['frames'] < frames:
            position = progress['frames'] * 2
            chunk = samples[position:position + needed * 2]
            progress['frames'] += len(chunk) // 2
            needed = yield chunk

    generator = playback()
    next(generator)
    with miniaudio.PlaybackDevice(output_format=miniaudio.SampleFormat.SIGNED16, nchannels=2, sample_rate=44100) as device:
        device.start(generator)
        started = time.monotonic()
        while time.monotonic() - started < 40:
            if progress['frames'] >= 1367100 and time.monotonic() - started >= 31:
                return
            time.sleep(1)
    raise TaskError('音频播放进度不足')

@contextlib.contextmanager
def account_lock(uid):
    name = hashlib.sha256(str(uid).encode()).hexdigest()[:16]
    path = Path(tempfile.gettempdir()) / ('ncm_tasks_' + name + '.lock')
    with path.open('a+b') as handle:
        handle.seek(0, 2)
        if handle.tell() == 0:
            handle.write(b'0')
            handle.flush()
        handle.seek(0)
        try:
            if os.name == 'nt':
                import msvcrt
                msvcrt.locking(handle.fileno(), msvcrt.LK_NBLCK, 1)
            else:
                import fcntl
                fcntl.flock(handle.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
        except OSError:
            raise TaskError('同账号已有脚本在运行') from None
        try:
            yield None
        finally:
            handle.seek(0)
            if os.name == 'nt':
                msvcrt.locking(handle.fileno(), msvcrt.LK_UNLCK, 1)
            else:
                fcntl.flock(handle.fileno(), fcntl.LOCK_UN)

def daily_income_status(client):
    try:
        return client.daily_income()
    except TaskError as error:
        return {'date': datetime.now(BEIJING).date().isoformat(), 'amount': None, 'complete': False, 'reason': str(error)}

def daily_withdrawal_status(client):
    try:
        return client.withdrawal_history()
    except TaskError as error:
        return {'date': datetime.now(BEIJING).date().isoformat(), 'amount_cash': None, 'amount_cloud_beans': None, 'count': None, 'complete': False, 'reason': str(error)}

def account_summary(client):
    '''Lightweight status used by the desktop account list.'''

    return {'balance': client.balance(), 'daily_income': daily_income_status(client), 'daily_withdrawal': daily_withdrawal_status(client)}

def show_status(client):
    return {'balance': client.balance(), 'daily_income': daily_income_status(client), 'daily_withdrawal': daily_withdrawal_status(client), 'tasks': [{key: row.get(key) for key in ('taskName', 'taskId', 'status', 'completed')} for row in client.tasks()], 'chances': {name: client.data('/middle/play/lottery/day/chance/get', {'playId': aid}) for name, aid, *_ in ACTIVITIES}}

def run_account(cookie, options, account):
    client = Client(cookie)
    try:
        uid = client.identity()
        with account_lock(uid):
            if options.status:
                details = account_summary(client) if getattr(options, 'account_summary', False) else show_status(client)
                report = {'account': account, 'uid': str(uid), **details}
                print(json.dumps(report, ensure_ascii=False, indent=2), flush=True)
                return report
            runner = Runner(client, options, account)
            before = client.balance()
            print(f'\n[{account}] 当前云贝余额 {before}', flush=True)
            print('开始每日任务：基础奖励到账后继续领取翻倍和阶梯奖励', flush=True)
            for name in options.tasks.split(','):
                print(f'\n正在执行：{TASK_NAMES.get(name, name)}', flush=True)
                try:
                    getattr(runner, name)()
                except Exception as error:
                    message = str(error) if isinstance(error, TaskError) else type(error).__name__
                    runner.log(TASK_NAMES.get(name, name), '失败', message)
            for delay in (0, 5, 10, 15):
                if not runner.pending:
                    break
                if delay:
                    print(f'[{account}] 等待延迟流水复核（{delay} 秒）', flush=True)
                    time.sleep(delay)
                try:
                    runner.reconcile_pending()
                except TaskError as error:
                    runner.log('延迟流水复核', '待核验', str(error))
                    break
            try:
                runner.reconcile_game_stages()
            except TaskError as error:
                runner.log('活动阶梯复核', '待核验', str(error))
            try:
                after = client.balance()
            except TaskError as error:
                after = None
                runner.log('结束余额查询', '待核验', str(error))
            earned = sum((row.get('earned', 0) for row in runner.results))
            base = sum((row.get('earned', 0) for row in runner.results if row.get('reward_kind') != 'bonus'))
            bonus = earned - base
            daily = daily_income_status(client)
            withdrawal = daily_withdrawal_status(client)
            report = {'account': account, 'uid': str(uid), 'balance_before': before, 'balance_after': after, 'verified_earned': earned, 'base_earned': base, 'bonus_earned': bonus, 'daily_income': daily, 'daily_withdrawal': withdrawal, 'results': runner.results}
            print('\n' + format_summary(report), flush=True)
            return report
    finally:
        client.http.close()

def format_summary(report):
    lines = [f"[{report['account']}] 本次任务结束", f"基础 +{report.get('base_earned', 0)} 云贝；翻倍及额外阶梯 +{report.get('bonus_earned', 0)} 云贝", f"本次核验到账：+{report.get('verified_earned', 0)} 云贝", f"云贝余额：{report.get('balance_before', '?')} → {report['balance_after'] if report.get('balance_after') is not None else '待查询'}"]
    daily = report.get('daily_income') or {}
    if daily.get('amount') is not None:
        qualifier = '' if daily.get('complete') else '至少 '
        lines.append(f"今日累计获得（{daily.get('date')}）：{qualifier}{daily['amount']} 云贝")
    else:
        lines.append('今日累计获得：暂未查全，' + daily.get('reason', '统计未完成'))
    if daily.get('amount') is not None and not daily.get('complete'):
        lines.append('当日统计未完成：' + daily.get('reason', '流水尚未查全'))
    withdrawal = report.get('daily_withdrawal') or {}
    if withdrawal.get('amount_cash') is not None:
        qualifier = '' if withdrawal.get('complete') else '至少 '
        lines.append(f"今日成功提现（{withdrawal.get('date')}）：{qualifier}{withdrawal['amount_cash']} 元，{withdrawal.get('count', 0)} 笔")
    else:
        lines.append('今日成功提现：暂未查全，' + withdrawal.get('reason', '提现记录未查到'))
    failed = sum((row['status'] == '失败' for row in report.get('results', [])))
    pending = sum((row['status'] == '待核验' for row in report.get('results', [])))
    if failed or pending:
        lines.append(f"未完成：失败 {failed} 项，待核验 {pending} 项（未确认金额不计入本次到账）")
    return '\n'.join(lines)

def pushplus(reports):
    token = os.getenv('PUSH_PLUS_TOKEN') or os.getenv('NCM_PUSH_PLUS_TOKEN')
    if not token:
        return
    lines = []
    for report in reports:
        lines.append(report['account'] + '：' + report['error'] if report.get('error') else format_summary(report))
    try:
        response = requests.post('http://www.pushplus.plus/send', json={'token': token, 'title': '网易云任务中心', 'content': '\n'.join(lines), 'template': 'txt'}, timeout=(10, 20), allow_redirects=False)
        response.raise_for_status()
        checked(response.json(), 'PushPlus')
        print('PushPlus：汇总推送成功', flush=True)
        return
    except Exception as error:
        print(f'PushPlus：推送失败（{type(error).__name__}）', flush=True)

def bounded(value, low, high):
    number = int(value)
    if not low <= number <= high:
        raise argparse.ArgumentTypeError(f'数值必须在 {low}~{high}')
    return number

def parse_args(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--status', action='store_true', help='登录后只查询余额、任务和次数')
    parser.add_argument('--accounts-file', type=Path, help=argparse.SUPPRESS)
    parser.add_argument('--verbose', action='store_true', help='显示协议执行等详细进度')
    parser.add_argument('--log-file', type=Path, help='文本日志路径；默认保存到脚本旁 run_logs')
    parser.add_argument('--audit-ad-file', type=Path, help='离线识别广告入口或核验阶梯奖励快照，不联网')
    parser.add_argument('--tasks', default=os.getenv('NCM_TASKS', DEFAULT_TASKS))
    parser.add_argument('--listen-count', type=(lambda x: bounded(x, 0, 10)), default=os.getenv('NCM_LISTEN_COUNT', '10'))
    parser.add_argument('--listen-mode', choices=('protocol', 'audio'), default=os.getenv('NCM_LISTEN_MODE', 'protocol'), help='探索小众使用协议取流计时或系统音频播放，默认 protocol')
    parser.add_argument('--listen-timeout', type=(lambda x: bounded(x, 15, 600)), default=os.getenv('NCM_LISTEN_TIMEOUT', '90'), help='探索小众完成后等待基础流水的秒数，默认 90')
    parser.add_argument('--rain-rounds', type=(lambda x: bounded(x, 1, 6)), default=os.getenv('NCM_RAIN_ROUNDS', '6'))
    parser.add_argument('--max-draws', type=(lambda x: bounded(x, 1, 30)), default=os.getenv('NCM_MAX_DRAWS', '30'))
    parser.add_argument('--chance-rounds', type=(lambda x: bounded(x, 0, 10)), default=os.getenv('NCM_CHANCE_ROUNDS') or None, help='可选领取轮数上限，默认自动补足当天所需抽奖次数；0 关闭')
    parser.add_argument('--chance-until-stop', action='store_true', default=os.getenv('NCM_CHANCE_UNTIL_STOP', '').lower() in ('1', 'true', 'yes'), help=argparse.SUPPRESS)
    parser.add_argument('--chance-parallel', action='store_true', default=os.getenv('NCM_CHANCE_PARALLEL', '').lower() in ('1', 'true', 'yes'), help='三活动使用独立客户端和会话同时领取次数，分别停止')
    parser.add_argument('--ad-layers', type=(lambda x: bounded(x, 0, MAX_AD_LAYERS)), default=os.getenv('NCM_AD_LAYERS', str(MAX_AD_LAYERS)), help='每笔基础到账后续领服务端下发的阶梯，0 关闭，默认最多50层')
    parser.add_argument('--video-stages', type=(lambda x: bounded(x, 0, MAX_AD_LAYERS)), default=os.getenv('NCM_VIDEO_STAGES', str(MAX_AD_LAYERS)), help='看视频赚云贝执行至无可领阶梯，0 关闭，默认最多50阶')
    parser.add_argument('--ad-timeout', type=(lambda x: bounded(x, 15, 600)), default=os.getenv('NCM_AD_TIMEOUT', '30'), help='每层结算后等待新增流水的秒数')
    parser.add_argument('--concurrency', type=(lambda x: bounded(x, 1, 20)), default=os.getenv('NCM_CONCURRENCY', '1'), help='多账号并发数，默认 1 顺序执行；NCM_CONCURRENCY=3 表示最多 3 个账号同时跑')
    parser.add_argument('--report', type=Path, help='输出脱敏 JSON 运行结果')
    options = parser.parse_args(argv)
    allowed = set(TASK_NAMES)
    if any((name not in allowed for name in options.tasks.split(','))):
        parser.error('tasks 包含未知任务')
    return options

def load_accounts(options):
    source = os.getenv('NCM_COOKIE') or os.getenv('NCM_MUSIC_U')
    if not source:
        if not options.accounts_file:
            raise TaskError('请设置环境变量 NCM_COOKIE，或提供账号文件')
        try:
            source = options.accounts_file.read_text(encoding='utf-8-sig')
        except FileNotFoundError:
            raise TaskError('请填写 MUSIC_U 值或含 MUSIC_U 的完整 Cookie，每个账号一行') from None
        except OSError:
            raise TaskError('账号文件读取失败') from None
        return parse_cookie_values(source)
    return parse_cookie_values(source)

def load_numbered_env(*names):
    '''Read base plus numbered variants (base, base1..base99) as one account each.'''

    rows = []
    for name in names:
        base = os.getenv(name)
        if base and base.strip():
            rows.append((name, base.strip()))
        for index in range(1, 100):
            value = os.getenv(f'{name}{index}')
            if not value:
                continue
            if value.strip():
                rows.append((f'{name}{index}', value.strip()))
    expanded = []
    for name, value in rows:
        if '\n' in value or '&' in value:
            expanded.extend(((name, part.strip()) for part in value.replace('&', '\n').splitlines()
                 if part.strip()))
        else:
            expanded.append((name, value))
    seen, ordered = set(), []
    for name, value in expanded:
        if value not in seen:
            seen.add(value)
            ordered.append((name, value))
    return ordered

def load_login_inputs(options):
    rows = load_numbered_env('NCM_COOKIE', 'NCM_MUSIC_U')
    if rows:
        return list(dict.fromkeys((value for _, value in rows)))
    return load_accounts(options)

def execute_accounts(cookies, options, on_account=None, account_labels=None):
    reports = [None] * len(cookies)
    def run_one(index, cookie):
        account = account_labels[index - 1] if account_labels and index <= len(account_labels) else f'账号{index}'
        try:
            report = run_account(cookie, options, account)
            reports[index - 1] = report
        except Exception as error:
            message = str(error) if isinstance(error, TaskError) else type(error).__name__
            print(f'[{account}] 失败：{message}', flush=True)
            reports[index - 1] = {'account': account, 'error': message}
        if on_account:
            try:
                on_account(index, len(cookies), reports[index - 1])
                return
            except Exception:
                pass

    workers = max(1, getattr(options, 'concurrency', 1))
    if workers > 1 and len(cookies) > 1:
        print(f'并发执行：{min(workers, len(cookies))} 个账号同时运行', flush=True)
        with ThreadPoolExecutor(max_workers=min(workers, len(cookies))) as executor:
            jobs = [executor.submit(run_one, index, cookie) for index, cookie in enumerate(cookies, 1)]
            for job in jobs:
                job.result()
    else:
        for index, cookie in enumerate(cookies, 1):
            run_one(index, cookie)
    reports = [row for row in reports if row is not None]
    if options.report:
        options.report.parent.mkdir(parents=True, exist_ok=True)
        options.report.write_text(json.dumps(reports, ensure_ascii=False, indent=2), encoding='utf-8')
    if not options.status:
        pushplus(reports)
    return int(any((report.get('error') or any((row['status'] in ('失败', '待核验') for row in report.get('results', []))) for report in reports)))

class TextLog:
    '''Mirror human-readable output to UTF-8 text without storing credentials.'''

    def __init__(self, console, file):
        self.console, self.file = console, file

    def write(self, value):
        self.console.write(value)
        return self.file.write(value)

    def flush(self):
        self.console.flush()
        self.file.flush()


def main(argv=None):
    options = parse_args(argv)
    if options.audit_ad_file:
        try:
            report = audit_ad_file(options.audit_ad_file)
        except (TaskError, OSError, ValueError) as error:
            print('离线广告核验失败：' + (str(error) if isinstance(error, TaskError) else type(error).__name__), file=sys.stderr)
            return 2
        text = json.dumps(report, ensure_ascii=False, indent=2)
        print(text)
        if options.report:
            options.report.parent.mkdir(parents=True, exist_ok=True)
            options.report.write_text(text, encoding='utf-8')
        return 0
    try:
        cookies = load_login_inputs(options)
    except TaskError as error:
        print(str(error), file=sys.stderr)
        return 2
    if options.status and not options.log_file:
        return execute_accounts(cookies, options)
    path = options.log_file or application_directory() / 'run_logs' / (datetime.now(BEIJING).strftime('%Y%m%d-%H%M%S-%f') + '.txt')
    try:
        path.parent.mkdir(parents=True, exist_ok=True)
        handle = path.open('a', encoding='utf-8', buffering=1)
    except OSError:
        print('文本日志创建失败，请检查 --log-file 路径', file=sys.stderr)
        return 2
    with handle:
        with contextlib.redirect_stdout(TextLog(sys.stdout, handle)):
            print('文本日志：' + str(path), flush=True)
            return execute_accounts(cookies, options)

if __name__ == '__main__':
    sys.exit(main())