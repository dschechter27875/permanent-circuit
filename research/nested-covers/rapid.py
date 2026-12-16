import sys
import dn,cover,reuse
from synthesize import _Highs
# Bound exploration. Unsuccessful solves cannot contribute to the exact checker.
orig=_Highs.run
def limited(s):
 s.setOptionValue('simplex_iteration_limit',2500)
 s.setOptionValue('time_limit',max(0.2,s.getRunTime()+.12))
 r=orig(s)
 if int(s.getModelStatus())!=7:
    s.clearSolver()
    s.setOptionValue('simplex_iteration_limit',5000)
    s.setOptionValue('time_limit',s.getRunTime()+.35)
    r=orig(s)
 return r
_Highs.run=limited
if __name__=='__main__':
 dn.run(*sys.argv[1:])
