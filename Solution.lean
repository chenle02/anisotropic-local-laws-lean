import AnisotropicLocalLaws

/-! # Solution

The Challenge states its theorems under the library's own names, so the library itself is the
solution: the comparator checks that each theorem of `comparator.json`, as the library proves it,
has exactly the type that `Challenge.lean` states, and that every definition the type uses is the
same declaration on both sides.
-/
