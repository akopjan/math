module

public import FlatDurer.Certificate.RobustEncoding
public import FlatDurer.Certificate.Inputs00
public import FlatDurer.Certificate.Inputs01

public section

/-! Robust test of the inequality tags, by evaluation in the kernel. -/

namespace FlatDurer.Cert

theorem ineqR0 : tags0.all ineqOK = true := by decide +kernel

theorem ineqR1 : tags1.all ineqOK = true := by decide +kernel

theorem ineqR2 : tags2.all ineqOK = true := by decide +kernel

theorem ineqR3 : tags3.all ineqOK = true := by decide +kernel

end FlatDurer.Cert
