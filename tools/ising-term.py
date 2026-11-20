#!/usr/bin/env python3
# Turn isinglass's Agda proof (stdin)
#
#   Proof.fN
#       b1  -- fK                 bridges, one per line
#       ...
#     where
#     module Proof {R : Set}
#         (fK : ...)             parameters, one per line
#         ...
#       where
#       defs
#
# into one expression (checkFromStringTC parses expressions, not modules):
#
#   (λ {R : Set}
#      (fK : ...) ... →
#      let defs
#      in fN)
#     b1
#     ...
import sys

lines = sys.stdin.read().rstrip('\n').split('\n')
try:
    head = lines[0].strip()
    w = lines.index('  where')
    m = lines.index('    where', w)
    assert lines[w + 1].strip() == 'module Proof {R : Set}', lines[w + 1]
except (ValueError, AssertionError, IndexError) as e:
    sys.exit('ising-term.py: unexpected isinglass output (%s)' % e)

bridges = [l.split('  --')[0].strip() for l in lines[1:w]]
params = [l.strip() for l in lines[w + 2:m]]
defs = [l[4:] for l in lines[m + 1:]]       # definitions are indented by 4
refutation = head.split('.', 1)[1]

# layout: the definitions of the let block start in column 7
out = ['(λ {R : Set}']
out += ['   ' + p for p in params[:-1]]
out += ['   ' + params[-1] + ' →'] if params else []
out += ['   let ' + defs[0]] + ['       ' + d for d in defs[1:]]
out += ['   in %s)' % refutation]
out += ['  ' + b for b in bridges]
print('\n'.join(out))
