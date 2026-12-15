module

public import FlatDurer.Certificate.RobustEncoding
public import FlatDurer.Certificate.Inputs06
public import FlatDurer.Certificate.Inputs07

public section

/-! Robust test of the inequality tags, by evaluation in the kernel. -/

namespace FlatDurer.Cert

theorem ineqR12 : tags12.all ineqOK = true := by decide +kernel

theorem ineqR13 : tags13.all ineqOK = true := by decide +kernel

theorem ineqR14 : tags14.all ineqOK = true := by decide +kernel

theorem ineqR15 : tags15.all ineqOK = true := by decide +kernel

end FlatDurer.Cert
