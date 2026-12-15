module

public import Durer.Champions.Tet70ZeroDeg3.Weak.Data

public section

namespace Durer.Champions.Tet70ZeroDeg3.Weak

open Durer.AsymptoticCapBridge

set_option maxHeartbeats 1000000

theorem hPathCert_1 :
    ((weakCerts.drop 21).take 21).all (checkWeakPathCert weakC weakPtsI weakDist3I) = true := by decide +kernel

end Durer.Champions.Tet70ZeroDeg3.Weak

end
