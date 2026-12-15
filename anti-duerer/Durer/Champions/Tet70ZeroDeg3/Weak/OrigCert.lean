module

public import Durer.Champions.Tet70ZeroDeg3.Weak.Data
public import Durer.Champions.Tet70ZeroDeg3.Weak.Clauses

public section

namespace Durer.Champions.Tet70ZeroDeg3.Weak

open Durer.AsymptoticCapBridge

set_option maxHeartbeats 1000000

theorem hOrig : checkWeakOrigRange weakC weakNbrs weakVarOf weakCerts clauseDB 0 nOrig = true := by decide +kernel

end Durer.Champions.Tet70ZeroDeg3.Weak

end
