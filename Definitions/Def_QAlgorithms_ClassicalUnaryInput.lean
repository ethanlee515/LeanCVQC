import Definitions.Def_QAlgorithms_ClassicalStringComputability

namespace QAlgorithms.Complexity

/-- Copied from `ShiBQP.unary`: the unary encoding `1^n`. -/
def unary (n : ℕ) : Str := List.replicate n true

end QAlgorithms.Complexity
