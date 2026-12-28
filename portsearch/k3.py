"""Full-k3 orchestration: proved disconnected exclusion plus connected search."""

from .component_verify import verify_k3_campaign
from .components import certify_disconnected_k3
from .matching import MatchingProblem, run as run_matching


def run(*, resume=None, max_models=1000, **options):
    """Return a checked full-scope checkpoint, not a counterexample claim.

    Word compilation remains opt-in. The connected remainder has no additional
    geometric restriction. The complete disconnected certificate is always retained
    and replayed; a connected-only matching receipt cannot replace it.
    """
    if resume is not None:
        verify_k3_campaign(resume, drat_trim=options.get('drat_trim'),
                           timeout=options.get('audit_timeout', 60))
        disconnected, previous = resume['disconnected'], resume['connected']
    else:
        disconnected, previous = certify_disconnected_k3(), None
    options.setdefault('oracle', 'goals')
    options.setdefault('seeds', True)
    options.setdefault('support_bounds', True)
    # Component proofs are ordinary transferable word rules under this same
    # global odd-B goal, even when their original witnesses were even pieces.
    supplied = list(disconnected['rules']) + list(options.pop('admitted_rules', ()))
    connected = run_matching(MatchingProblem.uniform(3, connectivity='connected'),
                            resume=previous, max_models=max_models, admitted_rules=supplied, **options)
    result = {'schema': 'portsearch-k3-campaign-v1', 'disconnected': disconnected,
              'connected': connected, 'audit': None}
    result['audit'] = verify_k3_campaign(result, drat_trim=options.get('drat_trim'),
                                       timeout=options.get('audit_timeout', 60))
    return result
