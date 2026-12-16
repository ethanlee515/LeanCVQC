import Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedPolarization

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option cleanup.letToHave false

namespace QSampVerif

open scoped Classical Matrix

noncomputable section

private abbrev Drop {A I : Type*} (e : A ↪ I) := {i : I // i ∉ Set.range e}

private def terminalDiscardedRowsEquiv {A I J : Type*} (e : I ≃ J)
    (selected : A ↪ I) (selected' : A ↪ J) (h : ∀ a, e (selected a) = selected' a) :
    Drop selected ≃ Drop selected' :=
  Equiv.subtypeEquiv e fun i => not_congr (by
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨a,(h a).symm.trans (congrArg e ha)⟩
    · rintro ⟨a,ha⟩
      exact ⟨a,e.injective ((h a).trans ha)⟩)

/-- A common selected chart carries the whole original discarded
terminal word by the corresponding complement equivalence. -/
def mbqcOriginalTerminalDiscardedWordsEquiv {A I J : Type*} (e : I ≃ J)
    (selected : A ↪ I) (selected' : A ↪ J) (h : ∀ a, e (selected a) = selected' a) :
    (Drop selected → Bool) ≃ (Drop selected' → Bool) :=
  Equiv.arrowCongr (terminalDiscardedRowsEquiv e selected selected' h) (Equiv.refl Bool)

/-- Successive charts transport the discarded word along the composite row map. -/
theorem mbqcOriginalTerminalDiscardedWordsEquiv_trans {A I J K : Type*}
    (e : I ≃ J) (f : J ≃ K) (s : A ↪ I) (t : A ↪ J) (u : A ↪ K)
    (he : ∀ a, e (s a) = t a) (hf : ∀ a, f (t a) = u a) :
    (mbqcOriginalTerminalDiscardedWordsEquiv e s t he).trans
      (mbqcOriginalTerminalDiscardedWordsEquiv f t u hf) =
      mbqcOriginalTerminalDiscardedWordsEquiv (e.trans f) s u (fun a => (congrArg f (he a)).trans (hf a)) := by
  apply Equiv.ext
  intro x
  funext i
  apply congrArg x
  exact Subtype.ext rfl

/-- Transport preserves a discarded terminal letter on its physical row. -/
theorem mbqcOriginalTerminalDiscardedWordsEquiv_letter {A I J : Type*}
    (e : I ≃ J) (s : A ↪ I) (t : A ↪ J) (h : ∀ a, e (s a) = t a)
    (x : Drop s → Bool) (i : Drop s) (hi : e i.val ∉ Set.range t) :
    mbqcOriginalTerminalDiscardedWordsEquiv e s t h x ⟨e i.val,hi⟩ = x i := by
  change x ((terminalDiscardedRowsEquiv e s t h).symm ⟨e i.val,hi⟩) = x i
  exact congrArg x (Subtype.ext (e.symm_apply_apply i.val))

/-- The conditional discarded word average has the same denominator
on the two transported terminal charts. -/
theorem mbqcOriginalTerminalDiscardedWords_card {A I J : Type*} [Finite I] [Finite J]
    (e : I ≃ J) (selected : A ↪ I) (selected' : A ↪ J) (h : ∀ a, e (selected a) = selected' a) :
    let _ : Fintype (Drop selected) := Fintype.ofFinite _
    let _ : Fintype (Drop selected') := Fintype.ofFinite _
    Fintype.card (Drop selected → Bool) = Fintype.card (Drop selected' → Bool) := by
  intro _ _
  exact Fintype.card_congr (mbqcOriginalTerminalDiscardedWordsEquiv e selected selected' h)

private theorem terminalMergedWord_parts {A I : Type*} (selected : A ↪ I) (z : Drop selected → Bool) (x : A → Bool) :
    (∀ i : Drop selected, mbqcOriginalTerminalMergedWord selected z x i.val = z i) ∧
      ∀ a, mbqcOriginalTerminalMergedWord selected z x (selected a) = x a := by
  let E := mbqcOriginalTerminalSelectionBasis selected Unit
  have h := E.apply_symm_apply (z,x,())
  exact ⟨fun i => congrFun (congrArg Prod.fst h) i,fun a => congrFun (congrArg (fun t => t.2.1) h) a⟩

/-- Transporting both parts of a terminal word preserves the exact
merged ciphertext coordinate, retaining the original selected labels. -/
theorem mbqcOriginalTerminalMergedWord_transport {A I J : Type*} (e : I ≃ J)
    (selected : A ↪ I) (selected' : A ↪ J) (h : ∀ a, e (selected a) = selected' a)
    (z : Drop selected → Bool) (x : A → Bool) :
    let carry := mbqcOriginalTerminalDiscardedWordsEquiv e selected selected' h
    (Equiv.arrowCongr e (Equiv.refl Bool)) (mbqcOriginalTerminalMergedWord selected z x) =
      mbqcOriginalTerminalMergedWord selected' (carry z) x := by
  intro carry
  let drop := terminalDiscardedRowsEquiv e selected selected' h
  have hLeft := terminalMergedWord_parts selected z x
  have hRight := terminalMergedWord_parts selected' (carry z) x
  funext j
  change mbqcOriginalTerminalMergedWord selected z x (e.symm j) =
    mbqcOriginalTerminalMergedWord selected' (carry z) x j
  by_cases hj : j ∈ Set.range selected'
  · obtain ⟨a,rfl⟩ := hj
    have hBack : e.symm (selected' a) = selected a :=
      (congrArg e.symm (h a).symm).trans (e.symm_apply_apply _)
    rw [hBack]
    exact (hLeft.2 a).trans (hRight.2 a).symm
  · let i : Drop selected' := ⟨j,hj⟩
    exact (hLeft.1 (drop.symm i)).trans (hRight.1 i).symm

/-- The effective ciphertext submatrix for a discarded word is
the same rectangular operator on either physical roster chart. -/
theorem mbqcOriginalTerminalCipherSlice_transport {A I J Q O : Type*} (e : I ≃ J)
    (selected : A ↪ I) (selected' : A ↪ J) (h : ∀ a, e (selected a) = selected' a)
    (cipher : (I → Bool) → Q) (N : Matrix O Q ℂ) (z : Drop selected → Bool) :
    let word := Equiv.arrowCongr e (Equiv.refl Bool)
    let carry := mbqcOriginalTerminalDiscardedWordsEquiv e selected selected' h
    N.submatrix id (cipher ∘ mbqcOriginalTerminalMergedWord selected z) =
      N.submatrix id (cipher ∘ word.symm ∘ mbqcOriginalTerminalMergedWord selected' (carry z)) := by
  intro word carry
  ext o x
  change N o (cipher (mbqcOriginalTerminalMergedWord selected z x)) =
    N o (cipher (word.symm (mbqcOriginalTerminalMergedWord selected' (carry z) x)))
  apply congrArg (N o ∘ cipher)
  apply word.injective
  rw [word.apply_symm_apply]
  exact mbqcOriginalTerminalMergedWord_transport e selected selected' h z x

end

end QSampVerif
