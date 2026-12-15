module

public import FlatDurer.Certificate.RobustEncoding
public import FlatDurer.Certificate.Inputs02
public import FlatDurer.Certificate.Inputs03

public section

/-! Robust test of the inequality tags, by evaluation in the kernel. -/

namespace FlatDurer.Cert

theorem ineqR4 : tags4.all ineqOK = true := by decide +kernel

theorem ineqR5 : tags5.all ineqOK = true := by decide +kernel

theorem ineqR6 : tags6.all ineqOK = true := by decide +kernel

theorem ineqR7 : tags7.all ineqOK = true := by decide +kernel

end FlatDurer.Cert
