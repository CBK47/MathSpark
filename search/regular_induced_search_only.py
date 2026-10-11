"""Search adapter: candidates only; deliberately performs no exhaustive verification."""
from . import regular_induced as base

PARAMS = base.PARAMS


def search(params, budget_s, log):
    result = base.search(params, budget_s, log)
    if result.get('certificate'):
        result['status'] = 'candidate'
        result['note'] = 'Unverified search-only candidate; no bound claimed.'
    return result


def verify(certificate, params=None):
    return None  # forge.run records verified=null; CPU/GPU checks remain separate.
