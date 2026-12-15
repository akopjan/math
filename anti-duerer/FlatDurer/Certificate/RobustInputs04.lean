module

public import FlatDurer.Certificate.RobustEncoding
public import FlatDurer.Certificate.Inputs08
public import FlatDurer.Certificate.Inputs09

public section

/-! Robust test of the inequality tags, by evaluation in the kernel. -/

namespace FlatDurer.Cert

theorem ineqR16 : tags16.all ineqOK = true := by decide +kernel

theorem ineqR17 : tags17.all ineqOK = true := by decide +kernel

theorem ineqR18 : tags18.all ineqOK = true := by decide +kernel

theorem ineqR19 : tags19.all ineqOK = true := by decide +kernel

end FlatDurer.Cert
