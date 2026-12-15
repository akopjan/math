module

public import FlatDurer.Certificate.RobustEncoding
public import FlatDurer.Certificate.Inputs10
public import FlatDurer.Certificate.Inputs11

public section

/-! Robust test of the inequality tags, by evaluation in the kernel. -/

namespace FlatDurer.Cert

theorem ineqR20 : tags20.all ineqOK = true := by decide +kernel

theorem ineqR21 : tags21.all ineqOK = true := by decide +kernel

theorem ineqR22 : tags22.all ineqOK = true := by decide +kernel

theorem ineqR23 : tags23.all ineqOK = true := by decide +kernel

end FlatDurer.Cert
