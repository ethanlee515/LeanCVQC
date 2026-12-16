import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphCodeOrderFiber
import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphRecordedRoster
import Theorems.Lem_QSampVerif_ProtocolOriginalGraphFaultGeometry
import Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedSelectionTransport

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 14500
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout Distillation
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs protocolPreparationGeometry
  protocolPreparationFrontSetup

private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := Fin (protocolPreparationJobs lam C).length
private abbrev Copies (lam : ℕ) (C : TargetCircuit) (j : Jobs lam C) :=
  (protocolPreparationJobs lam C)[j].copies (TargetOriginalTreeDepth lam C)
private abbrev Rows (p : List MBQCCopyPlan) := Σ i : Fin p.length, Fin p[i].shape.rows
private abbrev Drop {A I : Type*} (e : A ↪ I) := {i : I // i ∉ Set.range e}

private theorem preparationRunMask {k : PreparationTreeKind} {d bits : ℕ} (v : ℕ)
    (π : Equiv.Perm (Fin (3*7^v))) (tape : PreparationRunTape k d bits) :
    mbqcRealMask (preparationRunPlans v π tape) = List.ofFn (fun i => !(tape.trapMask.val i)) := by
  simp only [mbqcRealMask,preparationRunPlans,mbqcPrivateCopyPlans,List.map_ofFn]
  congr 1
  funext i
  change (mbqcPrivateCopyPlan _ _ _ (tape.trapMask.val i) (tape.colors i)).choice.isReal = !(tape.trapMask.val i)
  cases tape.trapMask.val i <;> rfl

/-- The pristine roster disclosures keep each job's exact ordered
selection throughout a conditional code and order average. -/
theorem originalRankedGraphCodeOrderFiber_pristineReveal (lam : ℕ) (C : TargetCircuit) (boundary : ℕ)
    (x y : OriginalRankedGraphCoins lam C)
    (hBackground : (originalRankedGraphCodeOrderFiber lam C x).1 = (originalRankedGraphCodeOrderFiber lam C y).1)
    (j : Jobs lam C) :
    let v := TargetOriginalCodeLevel lam C
    let d := TargetOriginalTreeDepth lam C
    let bits := protocolCoinPrecision (protocolScale lam C.encode.length)
    let jobs := protocolPreparationJobs lam C
    let reveal (r : OriginalRankedGraphCoins lam C) :=
      let tape := protocolNativePristineRankedRosterTape lam C boundary r
      preparationRosterRevealRows v d bits (protocolPrivatePermutation lam C boundary tape)
        jobs (protocolPreparationRunTapes lam C boundary tape)
    (reveal x).getD j.val ([],[]) = (reveal y).getD j.val ([],[]) := by
  intro v d bits jobs reveal
  let k := jobs[j]
  let slot : PreparationCoinSlot := ⟨1,Copies lam C j,Copies lam C j⟩
  let rank (r : OriginalRankedGraphCoins lam C) := (protocolPreparationPermutationFields lam C r.2).2 j
  let ex (r : OriginalRankedGraphCoins lam C) := protocolPreparationExactCoinFields lam C r.1
  let seed (r : OriginalRankedGraphCoins lam C) := slot.encode bits ((fun _ => (ex r).2.1 j),(ex r).2.2 j) (rank r)
  let run (r : OriginalRankedGraphCoins lam C) := preparationRunTapeFromWord k d bits (List.ofFn (seed r))
  let priv (r : OriginalRankedGraphCoins lam C) := protocolNativePristineRankedRosterTape lam C boundary r
  let code (r : OriginalRankedGraphCoins lam C) := protocolPrivatePermutation lam C boundary (priv r)
  let plans (r : OriginalRankedGraphCoins lam C) := preparationRunPlans v (code r) (run r)
  have hRanks : rank x = rank y :=
    congrArg (fun b : OriginalRankedGraphCodeOrderBackground lam C => b.2.2.2 j) hBackground
  have hRow (r : OriginalRankedGraphCoins lam C) :
      (reveal r).getD j.val ([],[]) = (mbqcRealMask (plans r),mbqcRealPositions (plans r)) := by
    have hTape : (protocolPreparationRunTapes lam C boundary (priv r))[j.val]? = some (List.ofFn (seed r)) := by
      have h := protocolPreparationRunTapes_encodedField lam C (List.replicate boundary false) r j
      simpa only [priv,protocolNativePristineRankedRosterTape,List.length_replicate] using h
    have hPair : (jobs.zip (protocolPreparationRunTapes lam C boundary (priv r)))[j.val]? =
        some (k,List.ofFn (seed r)) := List.getElem?_zip_eq_some.mpr ⟨List.getElem?_eq_getElem j.isLt,hTape⟩
    change (preparationRosterRevealRows v d bits (code r) jobs (protocolPreparationRunTapes lam C boundary (priv r))).getD
      j.val ([],[]) = _
    rw [List.getD_eq_getElem?_getD]
    simp only [preparationRosterRevealRows,List.getElem?_map,hPair,Option.map_some,Option.getD_some]
    rfl
  have hFit : k.realCopies d ≤ k.copies d := by unfold PreparationTreeKind.copies; omega
  have hMask (r : OriginalRankedGraphCoins lam C) : (run r).trapMask = permutationSelection hFit (rank r) := by
    have h := (preparationRunTapeFromWord_decoded k d bits (seed r)).2.2
    change (run r).trapMask = permutationSelection hFit (slot.decode bits (seed r)).2 at h
    simpa only [seed,PreparationCoinSlot.decode_encode] using h
  have hReal : mbqcRealMask (plans x) = mbqcRealMask (plans y) :=
    (preparationRunMask v (code x) (run x)).trans
      ((congrArg (fun m => List.ofFn (fun i => !(m.val i)))
        ((hMask x).trans ((congrArg (permutationSelection hFit) hRanks).trans (hMask y).symm))).trans
          (preparationRunMask v (code y) (run y)).symm)
  have hLen : (plans x).length = (plans y).length :=
    (List.length_ofFn : (plans x).length = k.copies d).trans
      (List.length_ofFn : (plans y).length = k.copies d).symm
  exact (hRow x).trans ((Prod.ext hReal (by simp only [mbqcRealPositions,hReal,hLen])).trans (hRow y).symm)

/-- The original reveal message is identical throughout the hidden
code and order fiber of its actual public roster selection. -/
theorem originalRankedGraphCodeOrderFiber_pristineDisclosure (lam : ℕ) (C : TargetCircuit) (boundary : ℕ)
    (x y : OriginalRankedGraphCoins lam C)
    (hBackground : (originalRankedGraphCodeOrderFiber lam C x).1 = (originalRankedGraphCodeOrderFiber lam C y).1) :
    protocolPreparationReveal lam C boundary (protocolNativePristineRankedRosterTape lam C boundary x) =
      protocolPreparationReveal lam C boundary (protocolNativePristineRankedRosterTape lam C boundary y) := by
  let tape (r : OriginalRankedGraphCoins lam C) := protocolNativePristineRankedRosterTape lam C boundary r
  let rows (r : OriginalRankedGraphCoins lam C) := protocolPreparationRevealRows lam C boundary (tape r)
  have hLen (r : OriginalRankedGraphCoins lam C) : (rows r).length = (protocolPreparationJobs lam C).length :=
    protocolPreparationRevealRows_length lam C boundary (tape r)
  have hRows : rows x = rows y := by
    apply List.ext_getElem ((hLen x).trans (hLen y).symm)
    intro i hx hy
    let j : Jobs lam C := ⟨i,hLen x ▸ hx⟩
    have h : (rows x).getD i ([],[]) = (rows y).getD i ([],[]) :=
      originalRankedGraphCodeOrderFiber_pristineReveal lam C boundary x y hBackground j
    rwa [List.getD_eq_getElem _ _ hx,List.getD_eq_getElem _ _ hy] at h
  rw [protocolPreparationReveal_eq,protocolPreparationReveal_eq]
  exact congrArg (fun r => tup (r.map preparationRevealRowCode)) hRows

private theorem rows_eq {p : List MBQCCopyPlan} (x y : Rows p)
    (hCopy : x.1.val = y.1.val) (hRow : x.2.val = y.2.val) : x = y := by
  rcases x with ⟨i,a⟩
  rcases y with ⟨j,b⟩
  obtain rfl := Fin.ext hCopy
  exact congrArg (Sigma.mk i) (Fin.ext hRow)

/-- Pull back a selected row from one reference roster and carry it
through the common master chart to another roster. -/
theorem mbqcOriginalRosterGeometryRows_pullback {p q q' : List MBQCCopyPlan}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (h' : p.map MBQCCopyPlan.dimensions = q'.map MBQCCopyPlan.dimensions) (a : Rows q) :
    mbqcOriginalRosterGeometryRows h' ((mbqcOriginalRosterGeometryRows h).symm a) =
      mbqcOriginalRosterGeometryRows (h.symm.trans h') a := rows_eq _ _ rfl rfl

private theorem terminalByLeaf_geometry {v d bits base ambient start start' gates reports : ℕ}
    {π π' : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes tapes' keys keys' : List Str}
    (R : FourRosterReplay v d bits base ambient start gates reports π jobs tapes keys)
    (T : FourRosterReplay v d bits base ambient start' gates reports π' jobs tapes' keys')
    (hGeo : (preparationRosterPlans v d bits π jobs tapes).map MBQCCopyPlan.dimensions =
      (preparationRosterPlans v d bits π' jobs tapes').map MBQCCopyPlan.dimensions)
    (hSelected : ∀ j, (R.originalRosterJobLeaves j).selected = (T.originalRosterJobLeaves j).selected)
    (a : Σ a : PreparationRosterLeaf d jobs, Fin (jobs[a.1].resourceRows v)) :
    mbqcOriginalRosterGeometryRows hGeo (R.originalRosterTerminalByLeaf a) = T.originalRosterTerminalByLeaf a := by
  let j := a.1.1
  let L := R.originalRosterJobLeaves j
  let M := T.originalRosterJobLeaves j
  let i := R.originalRosterSelectedIndex j a.1.2
  let i' := T.originalRosterSelectedIndex j a.1.2
  have hFirst : L.first = M.first :=
    (preparationRevealCopyOffset_eq _ _ _ _ _ _ R.rows j.val).trans
      (preparationRevealCopyOffset_eq _ _ _ _ _ _ T.rows j.val).symm
  have hGet : L.selected[i] = M.selected[i'] := by
    have h := congrArg (fun s : List ℕ => s.getD a.1.2.val 0) (hSelected j)
    have hL : a.1.2.val < L.selected.length := i.isLt
    have hM : a.1.2.val < M.selected.length := i'.isLt
    rw [List.getD_eq_getElem _ _ hL,List.getD_eq_getElem _ _ hM] at h
    exact h
  apply rows_eq
  · change L.first+L.selected[i] = M.first+M.selected[i']
    exact congrArg₂ Nat.add hFirst hGet
  · rfl

/-- In the literal pristine graph charts, changing the hidden code
and two order words carries selected leaves to the same physical
copy and row numbers. -/
theorem protocolNativeOriginalGraph_selectedRows_codeOrderFiber
    {Pprep : ℕ → TargetCircuit → Prover} {offset geometry physicalBase : Str → Str}
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (family : ℕ → TargetCircuit → PublicSource) (b : ℕ) (suffix : Str → Str)
    (lam : ℕ) (C : TargetCircuit) (x y : OriginalRankedGraphCoins lam C)
    (hBackground : (originalRankedGraphCodeOrderFiber lam C x).1 = (originalRankedGraphCodeOrderFiber lam C y).1)
    (a : OriginalRecordedSelectedRows lam C) :
    let boundary := (offset (commonInput lam C)).length
    let left := protocolNativePristineRankedRosterTape lam C boundary x
    let right := protocolNativePristineRankedRosterTape lam C boundary y
    let hGeo := (protocolRosterPlansFromTape_geometry lam C boundary left).trans
      (protocolRosterPlansFromTape_geometry lam C boundary right).symm
    mbqcOriginalRosterGeometryRows hGeo (protocolNativeOriginalGraph_selectedRows hLayout family b suffix lam C left a) =
      protocolNativeOriginalGraph_selectedRows hLayout family b suffix lam C right a := by
  intro boundary left right hGeo
  let R := protocolNativeOriginalGraph_geometryRoster hLayout family b suffix lam C left
  let T := protocolNativeOriginalGraph_geometryRoster hLayout family b suffix lam C right
  exact terminalByLeaf_geometry R T hGeo
    (fun j => congrArg Prod.snd (originalRankedGraphCodeOrderFiber_pristineReveal lam C boundary x y hBackground j)) a

/-- The actual ciphertext chart in a positive forest row is pulled
back to the common raw master chart. Transport of a discarded word
therefore gives exactly the same effective ciphertext submatrix. -/
theorem mbqcOriginalRosterGeometryCipherSlice_transport {A O : Type*} {p q q' : List MBQCCopyPlan}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (h' : p.map MBQCCopyPlan.dimensions = q'.map MBQCCopyPlan.dimensions)
    (selected : A ↪ Rows q) (selected' : A ↪ Rows q')
    (hSelected : ∀ a, mbqcOriginalRosterGeometryRows (h.symm.trans h') (selected a) = selected' a)
    (N : Matrix O (Rows p → Bool) ℂ) (z : Drop selected → Bool) :
    let e := mbqcOriginalRosterGeometryRows (h.symm.trans h')
    let carry := mbqcOriginalTerminalDiscardedWordsEquiv e selected selected' hSelected
    let cipher := (Equiv.arrowCongr (mbqcOriginalRosterGeometryRows h) (Equiv.refl Bool)).symm
    let cipher' := (Equiv.arrowCongr (mbqcOriginalRosterGeometryRows h') (Equiv.refl Bool)).symm
    N.submatrix id (cipher ∘ mbqcOriginalTerminalMergedWord selected z) =
      N.submatrix id (cipher' ∘ mbqcOriginalTerminalMergedWord selected' (carry z)) := by
  intro e carry cipher cipher'
  let m := Equiv.arrowCongr e (Equiv.refl Bool)
  have hCipher : (cipher : (Rows q → Bool) → (Rows p → Bool)) ∘ m.symm = cipher' := by
    funext w i
    change w (e (mbqcOriginalRosterGeometryRows h i)) = w (mbqcOriginalRosterGeometryRows h' i)
    exact congrArg w (rows_eq _ _ rfl rfl)
  have hSlice := mbqcOriginalTerminalCipherSlice_transport e selected selected' hSelected cipher N z
  exact hSlice.trans (congrArg (fun f => N.submatrix id (f ∘ mbqcOriginalTerminalMergedWord selected' (carry z))) hCipher)

end

end QSampVerif.HNTest.NativeMeasurement
