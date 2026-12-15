module

public import FlatDurer.Certificate.RobustEncoding
public import FlatDurer.Certificate.Inputs04
public import FlatDurer.Certificate.Inputs05

public section

/-! Robust test of the inequality tags, by evaluation in the kernel. -/

namespace FlatDurer.Cert

theorem ineqR8 : tags8.all ineqOK = true := by decide +kernel

theorem ineqR9 : tags9.all ineqOK = true := by decide +kernel

theorem ineqR10 : tags10.all ineqOK = true := by decide +kernel

theorem ineqR11 : tags11.all ineqOK = true := by decide +kernel

end FlatDurer.Cert
