module

public import FlatDurer.Analysis.Template

public section

/-!
# Analysis: the rows of the cells are the placed template rows (kernel check)
-/

namespace FlatDurer
namespace Analysis

theorem cell_rows : ∀ k < 4, ∀ i < 71, solidRow (cellIndex k i) = cellRow k (templateRow i) := by
  decide +kernel

end Analysis
end FlatDurer
