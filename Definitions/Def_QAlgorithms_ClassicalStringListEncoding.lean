import Definitions.Def_QAlgorithms_ClassicalStringComputability

namespace QAlgorithms.Complexity

/-- Copied from `ShiBQP.encStr`: a list of binary strings, length-prefixed and concatenated. -/
def encStr (ls : List Str) : Str := encNat ls.length ++ ls.flatten

end QAlgorithms.Complexity
