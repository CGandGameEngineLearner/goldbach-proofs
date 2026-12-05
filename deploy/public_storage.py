"""OSS and CDN operations for published website files. SDKs load only on cloud operations."""
import os
import re
from contextlib import contextmanager
from functools import lru_cache
from urllib.parse import urlsplit
from urllib.request import Request, urlopen


class StorageConfigError(RuntimeError):
    pass


def _required(name):
    value = os.environ.get(name, "")
    if not value:
        raise StorageConfigError(f"{name} is required")
    return value


def _safe_path(path):
    return all(re.fullmatch(r"[A-Za-z0-9._-]+", part) and part not in (".", "..")
               for part in path.split("/"))


def _check_key(key):
    if (not isinstance(key, str) or not key.startswith(("assets/site/", "uploads/sponsors/"))
            or not _safe_path(key)):
        raise ValueError("Invalid public website object key")


def _cdn_base_url():
    base = _required("GOLDBACH_CDN_BASE_URL")
    try:
        parsed = urlsplit(base)
    except ValueError:
        raise StorageConfigError("Invalid GOLDBACH_CDN_BASE_URL") from None
    prefix = parsed.path.strip("/")
    if (not base.startswith("https://") or not re.fullmatch(r"[A-Za-z0-9-]+(?:\.[A-Za-z0-9-]+)+", parsed.netloc)
            or "?" in base or "#" in base or "//" in parsed.path or any(c.isspace() for c in base)
            or not base.isprintable() or (prefix and not _safe_path(prefix))):
        raise StorageConfigError("GOLDBACH_CDN_BASE_URL must be an HTTPS domain with an optional path")
    path = "/" + prefix if prefix else ""
    return "https://" + parsed.netloc.lower() + path


def cdn_url(key):
    _check_key(key)
    return _cdn_base_url() + "/" + key


def verify_public_url(url, data, content_type):
    request = Request(url, headers={"Accept-Encoding": "identity", "Accept": content_type})
    with urlopen(request, timeout=15) as response:
        if (response.status != 200 or response.geturl() != url
                or response.headers.get_content_type() != content_type or response.read(len(data) + 1) != data):
            raise ValueError(f"Unexpected CDN response for {url}")


def verify_object(key, data, content_type):
    verify_public_url(cdn_url(key), data, content_type)


def _credentials():
    access_id = os.environ.get("OSS_ACCESS_KEY_ID")
    secret = os.environ.get("OSS_ACCESS_KEY_SECRET")
    token = os.environ.get("OSS_SESSION_TOKEN")
    role = os.environ.get("GOLDBACH_OSS_ECS_ROLE")
    if (role and (access_id or secret or token)) or (not role and not (access_id and secret)):
        raise StorageConfigError("Configure either the OSS_ACCESS_KEY_ID / OSS_ACCESS_KEY_SECRET pair "
                                 "(optionally OSS_SESSION_TOKEN) or GOLDBACH_OSS_ECS_ROLE")
    return _credential_client(role, access_id, secret, token)


@lru_cache(maxsize=1)
def _credential_client(role, access_id, secret, token):
    from alibabacloud_credentials.client import Client
    from alibabacloud_credentials.models import Config

    if role:
        return Client(Config(type="ecs_ram_role", role_name=role, disable_imds_v1=True))
    return Client(Config(type="sts" if token else "access_key", access_key_id=access_id,
                         access_key_secret=secret, security_token=token))


@contextmanager
def _sdk_call(operation):
    try:
        yield
    except StorageConfigError:
        raise
    except ImportError:
        raise RuntimeError("Install the Goldbach OSS and CDN Python SDK dependencies") from None
    except Exception as exc:
        # SDK error strings can include signed headers, tokens or raw response data.
        status = getattr(exc, "status_code", None)
        detail = f" (HTTP {status})" if isinstance(status, int) else ""
        raise RuntimeError(f"Alibaba Cloud {operation} failed{detail}") from None


def _bucket():
    bucket = _required("GOLDBACH_OSS_BUCKET")
    if not re.fullmatch(r"[a-z0-9][a-z0-9-]{1,61}[a-z0-9]", bucket):
        raise StorageConfigError("Invalid GOLDBACH_OSS_BUCKET name")
    return bucket


def _endpoint():
    endpoint = _required("GOLDBACH_OSS_ENDPOINT")
    match = re.fullmatch(r"(?:https://)?(oss-([a-z0-9]+(?:-[a-z0-9]+)+?)(?:-internal)?\.aliyuncs\.com)/?", endpoint)
    if not match:
        raise StorageConfigError("GOLDBACH_OSS_ENDPOINT must be a regional Alibaba Cloud OSS HTTPS endpoint")
    return "https://" + match[1], match[2]


def storage_target():
    """Identify the bucket and its public URL without loading credentials or SDKs."""
    return _bucket(), _endpoint()[1], _cdn_base_url()


@lru_cache(maxsize=2)
def _oss_client(endpoint, region, credentials):
    import alibabacloud_oss_v2 as oss

    def current_credentials():
        credential = credentials.get_credential()
        return oss.credentials.Credentials(credential.access_key_id, credential.access_key_secret,
                                           credential.security_token)

    config = oss.config.load_default()
    config.endpoint = endpoint
    config.region = region
    config.enabled_redirect = False
    config.connect_timeout = 5
    config.readwrite_timeout = 15
    config.credentials_provider = oss.credentials.CredentialsProviderFunc(current_credentials)
    return oss.Client(config)


def put_object(key, data: bytes, content_type, cache_control):
    _check_key(key)
    bucket, endpoint = _bucket(), _endpoint()
    with _sdk_call("PutObject"):
        import alibabacloud_oss_v2 as oss
        # The project bucket is private. Inherit its ACL on every upload.
        immutable = key.startswith("assets/site/")
        request = oss.PutObjectRequest(bucket=bucket, key=key, body=data, content_type=content_type,
                                       cache_control=cache_control, forbid_overwrite=immutable)
        try:
            _oss_client(*endpoint, _credentials()).put_object(request)
        except (oss.exceptions.OperationError, oss.exceptions.ServiceError) as exc:
            cause = exc.unwrap() if isinstance(exc, oss.exceptions.OperationError) else exc
            if not (immutable and getattr(cause, "status_code", None) == 409
                    and getattr(cause, "code", None) == "FileAlreadyExists"):
                raise
            # A concurrent or resumed release must still verify the existing object's bytes via CDN.


def _check_logo_revision(key):
    if not isinstance(key, str) or not re.fullmatch(r"uploads/sponsors/[1-9][0-9]*-[0-9]+\.png", key):
        raise ValueError("Expected a single public sponsor logo revision")


def delete_object(key):
    _check_logo_revision(key)
    bucket, endpoint = _bucket(), _endpoint()
    with _sdk_call("DeleteObject"):
        import alibabacloud_oss_v2 as oss
        _oss_client(*endpoint, _credentials()).delete_object(oss.DeleteObjectRequest(bucket=bucket, key=key))


def refresh_object(key):
    """Submit a refresh for one URL. CDN invalidation completes asynchronously."""
    _check_logo_revision(key)
    url = cdn_url(key)
    with _sdk_call("RefreshObjectCaches"):
        from alibabacloud_cdn20180510.client import Client
        from alibabacloud_cdn20180510.models import RefreshObjectCachesRequest
        from alibabacloud_tea_openapi.utils_models import Config

        config = Config(credential=_credentials(), protocol="HTTPS", endpoint="cdn.aliyuncs.com",
                        connect_timeout=5000, read_timeout=15000)
        response = Client(config).refresh_object_caches(RefreshObjectCachesRequest(
            object_path=url, object_type="File"))
        task_id = response.body.refresh_task_id
        if task_id:
            return task_id
    raise RuntimeError("CDN returned no refresh task ID")
