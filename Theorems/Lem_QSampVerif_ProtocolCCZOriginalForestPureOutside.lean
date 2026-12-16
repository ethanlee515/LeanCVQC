import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestPureNativeRead

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 14800
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open HonestSourceEval HNTest.NativeMeasurement
open scoped Classical Matrix

noncomputable section

private abbrev Root {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev Fresh (v lam ambient : ℕ) (C : TargetCircuit) :=
  TargetOriginalFreshPacket lam C × Fin (3*7^v) ↪ Fin ambient

variable {v depth ambient lam : ℕ} {C : TargetCircuit} {V : ClassicalVerifier} {x : Str}
variable {start gates reports : ℕ} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable (R : NativeCCZRun v depth ambient) (member : Root R → CCZPublicMembers depth)
variable (j : Root R) (node : CCZTreeNode depth)

private abbrev rank := (R.literalForestNodeEquiv (j,node)).val
private abbrev Pads (lam : ℕ) (C : TargetCircuit) (k : ℕ) := R.originalCCZForestSlots lam C k member → Pad (Positions v)

/-- The exact passive original amplitude is independent of every wire in
the current node's original physical bank. -/
theorem pureNodeOutside_supported {before after : List PreparationTreeKind}
    (Q : CCZGlobalPreparationLayout v depth ambient before after) (hChart : Q.place = (R.rootAt j).layout.place)
    (L : OriginalCCZPhysicalBoundaryFamily R member (rank R j node) V x start gates reports split tracks lam C)
    (geom : L.HasGeometry) (seed : Pads R member lam C (rank R j node))
    (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (clear : Root R → MagicSource depth → RegisterBasis v 3 → ℂ)
    (order : TargetCCZIndex lam C → Fin 3 → Bool) (fresh : Fresh v lam ambient C)
    (retired : Root R → QState ambient) (blank : QState ambient)
    (hFresh : ∀ i : Root R, Disjoint (Set.range fresh) (Set.range (R.rootAt i).layout.place))
    (hRet : ∀ i : Root R, (R.rootAt i).layout.TreeResidueSupported (member i)
      (R.originalCCZTreePrefix (rank R j node) i) (retired i))
    (hBlank : ∀ i : Root R, SupportedAwayFrom (Set.range (R.rootAt i).layout.place) blank)
    (a : R.OriginalCCZForestOutside (lam := lam) (C := C) member j node → Pad (Positions v)) :
    SupportedAwayFrom (Set.range (Q.fullBankPlace node (member j)))
      (pureNodeOutside R member j node L seed hSlots clear order fresh retired blank a) := by
  let k := rank R j node
  let E := R.originalCCZForestCutPadEquiv (lam := lam) (C := C) member j node tracks
  let p := E.symm ((E seed).1,a)
  let B := (L.witness p).layout
  let A := R.originalCCZReplayBlock B L.originalJobs j
  have place (i : Root R) : (R.originalCCZReplayBlock B L.originalJobs i).place = (R.rootAt i).layout.place :=
    replayBlock_place_eq L geom hSlots p i
  have hABA : A.fullBankPlace node (member j) = Q.fullBankPlace node (member j) := by
    unfold fullBankPlace
    rw [place j,hChart]
  have hRet' (i : Root R) : (R.originalCCZReplayBlock B L.originalJobs i).TreeResidueSupported (member i)
      (R.originalCCZTreePrefix k i) (retired i) := by
    simpa only [TreeResidueSupported,RetiredAgree,place i] using hRet i
  let ext := R.originalCCZForestTreeExternalKet B L.originalJobs k member gates reports hSlots clear
    (occupiedPadValue p) order fresh retired blank j
  have hDisjoint (i t : Root R) (hne : i ≠ t) :
      Disjoint (Set.range (R.originalCCZReplayBlock B L.originalJobs i).place)
        (Set.range (R.originalCCZReplayBlock B L.originalJobs t).place) := by
    rw [place i,place t]
    exact R.rootAt_disjoint i t hne
  have hExt : A.TreeExternal (member j) ext := by
    have ha := R.originalCCZForestTreeExternalKet_away_of_disjoint B L.originalJobs hDisjoint k member gates reports hSlots
      clear (occupiedPadValue p) order fresh (fun i => by rw [place i]; exact hFresh i) retired blank hRet' j
      (by rw [place j]; exact hBlank j)
    intro n x y hab
    apply ha x y
    intro wire hw
    exact hab wire (by rintro ⟨z,u,_,rfl⟩; exact hw ⟨(z,u),rfl⟩)
  have hs := (A.originalArbitraryFrontier_cut (member j) gates reports B.keyDigits hSlots
    (R.originalCCZForestPaddedColumns member clear (occupiedPadValue p) j)
    (R.originalCCZTreePrefix_next node (j := j)).1 (retired j) ext (hRet' j) hExt).1
  rw [← hABA]
  exact hs

/-- Every original passive pad word acts on the same normalized plain
outside column and the same retired reference, on the disclosed chart. -/
theorem pureNodeOutside_uniform_of_recorded
    (L : OriginalCCZPhysicalBoundaryFamily R member (rank R j node) V x start gates reports split tracks lam C)
    (seed : Pads R member lam C (rank R j node))
    (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (hBlock : ∀ p i, (R.originalCCZReplayBlock (L.witness p).layout L.originalJobs i).place = (R.rootAt i).layout.place)
    (hAux : ∀ p i n, n ∈ R.originalCCZTreeRest (rank R j node) i → ∀ a : CCZNodeAuxPacket,
      (R.originalCCZReplayBlock (L.witness p).layout L.originalJobs i).originalPacketPad (.inr (n,a))
        (L.witness p).layout.keyDigits = occupiedPadValue p (.inl (i,.inr (n,a))))
    (clear : Root R → MagicSource depth → RegisterBasis v 3 → ℂ)
    (order : TargetCCZIndex lam C → Fin 3 → Bool) (fresh : Fresh v lam ambient C)
    (retired : Root R → QState ambient) (blank : QState ambient)
    (leaf : Root R → Fin (14^depth) → Bool)
    (hClear : R.OriginalCCZForestClearInvariant leaf (rank R j node) clear)
    (code : ∀ p, (L.witness p).layout.perm = flatTrapPermutation R.π)
    (hOrder : ∀ p, FourRosterReplay.secrets (L.witness p).layout.tapes = FourRosterReplay.secrets (L.witness seed).layout.tapes)
    (place : R.OriginalCCZForestSlot lam C × Fin (3*7^v) ↪ Fin ambient)
    (hPlace : ∀ (i : Root R) a u, place (.inl (i,a),u) = (R.rootAt i).layout.place (a,u))
    (hFresh : ∀ a u, place (.inr a,u) = fresh (a,u)) :
    let k := rank R j node
    let J := R.OriginalCCZForestOutside (lam := lam) (C := C) member j node
    let all := R.originalCCZForestPlaceOn place (R.originalCCZForestSlots lam C k member)
    let out := R.originalCCZForestPlaceOn place J
    let ξ := R.originalCCZForestExterior all retired blank
    let B := (L.witness seed).layout
    let φ := R.originalCCZForestOutsideClearProduct member j node
      (R.originalCCZForestPreparedOutsideGroup B L.originalJobs member j node gates reports hSlots clear order)
    let key : (J → Pad (Positions v)) ≃ RegisterKeys v (R.originalCCZForestOutsideCount (lam := lam) (C := C) member j node) :=
      Equiv.arrowCongr (R.originalCCZForestSlotsIndex J) (Equiv.refl _)
    (∀ x : Qubits ambient, ξ (ambientPacketBasis all x).2 = (∏ i : Root R, retired i x) * blank x) →
    nativePlainMass φ = 1 ∧ ∀ a x,
      pureNodeOutside R member j node L seed hSlots clear order fresh retired blank a x =
        (packetBankPadMatrix R.π (key a) *ᵥ φ) (ambientPacketBasis out x).1 * ξ (ambientPacketBasis all x).2 := by
  intro k J all out ξ B φ key hξ
  refine ⟨R.originalCCZForestPreparedOutsideProduct_weight B L.originalJobs member j node gates reports hSlots clear order leaf hClear,?_⟩
  intro a x
  let E := R.originalCCZForestCutPadEquiv (lam := lam) (C := C) member j node tracks
  let p := E.symm ((E seed).1,a)
  let A := (L.witness p).layout
  let H := R.originalCCZForestOutsideGroupIndex (lam := lam) (C := C) member j node
  let I := R.originalCCZForestSlotsIndex J
  let G := R.originalCCZForestOutsideGroupEquiv (lam := lam) (C := C) member j node
  have hp : (E p).2 = a := congrArg Prod.snd (E.apply_symm_apply _)
  have hVal (z : J) : occupiedPadValue p z.val = a z := by
    have hz := (R.originalCCZForestCutPadEquiv_apply (lam := lam) (C := C) member j node tracks p).2.2 z
    change (E p).2 z = p ⟨z.val,z.2.1⟩ at hz
    rw [hp] at hz
    exact (occupiedPadValue_at p ⟨z.val,z.2.1⟩).trans hz.symm
  have hKey (r : Fin (R.originalCCZForestOutsideCount (lam := lam) (C := C) member j node)) :
      occupiedPadValue p (R.originalCCZForestOutsideGroupSlot (H.symm r)) = key a r := by
    have hz : G (H.symm r) = I.symm r := G.apply_symm_apply (I.symm r)
    change occupiedPadValue p (G (H.symm r)).val = a (I.symm r)
    exact (hVal _).trans (congrArg a hz)
  let old := R.originalCCZForestPreparedOutsideGroup A L.originalJobs member j node gates reports hSlots clear order
  let new := R.originalCCZForestPreparedOutsideGroup B L.originalJobs member j node gates reports hSlots clear order
  have hGroups : old = new := by
    funext g
    rcases g with (⟨i,c⟩|⟨i,n,z⟩)|c
    · rfl
    · exact congrArg (fun o => originalAuxRootBareColumn v o z)
        (replayBlock_auxOrder_eq L hSlots p seed i (hOrder p) n.1 z)
    · rfl
  have hTree (i : Root R) q u : place (.inl (i,q),u) = (R.originalCCZReplayBlock A L.originalJobs i).place (q,u) := by
    rw [hBlock p i]
    exact hPlace i q u
  have hCipher := R.originalCCZForestPreparedOutsideProduct_cipher_at A L.originalJobs (code p) member j node gates reports
    hSlots clear order fresh place hTree hFresh (occupiedPadValue p)
    (fun i n hn z => (hAux p i n hn z).symm) x
  dsimp only at hCipher
  have hPhi : R.originalCCZForestOutsideClearProduct member j node old = φ :=
    congrArg (R.originalCCZForestOutsideClearProduct member j node) hGroups
  rw [funext hKey, hPhi] at hCipher
  have hKet := R.originalCCZForestTreeOutsideKet_eq_groupProduct A L.originalJobs member j node gates reports hSlots
    clear (occupiedPadValue p) order fresh retired blank x
  exact hKet.trans (congrArg₂ (· * ·) hCipher.symm (hξ x).symm)

/-- Every original passive pad word acts on the same normalized plain
outside column and the same retired reference, on the disclosed chart. -/
theorem pureNodeOutside_uniform
    (L : OriginalCCZPhysicalBoundaryFamily R member (rank R j node) V x start gates reports split tracks lam C)
    (geometry : L.HasGeometry) (seed : Pads R member lam C (rank R j node))
    (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (clear : Root R → MagicSource depth → RegisterBasis v 3 → ℂ)
    (order : TargetCCZIndex lam C → Fin 3 → Bool) (fresh : Fresh v lam ambient C)
    (retired : Root R → QState ambient) (blank : QState ambient)
    (leaf : Root R → Fin (14^depth) → Bool)
    (hClear : R.OriginalCCZForestClearInvariant leaf (rank R j node) clear)
    (code : ∀ p, (L.witness p).layout.perm = flatTrapPermutation R.π)
    (hOrder : ∀ p, FourRosterReplay.secrets (L.witness p).layout.tapes = FourRosterReplay.secrets (L.witness seed).layout.tapes)
    (place : R.OriginalCCZForestSlot lam C × Fin (3*7^v) ↪ Fin ambient)
    (hPlace : ∀ (i : Root R) a u, place (.inl (i,a),u) = (R.rootAt i).layout.place (a,u))
    (hFresh : ∀ a u, place (.inr a,u) = fresh (a,u)) :
    let k := rank R j node
    let J := R.OriginalCCZForestOutside (lam := lam) (C := C) member j node
    let all := R.originalCCZForestPlaceOn place (R.originalCCZForestSlots lam C k member)
    let out := R.originalCCZForestPlaceOn place J
    let ξ := R.originalCCZForestExterior all retired blank
    let B := (L.witness seed).layout
    let φ := R.originalCCZForestOutsideClearProduct member j node
      (R.originalCCZForestPreparedOutsideGroup B L.originalJobs member j node gates reports hSlots clear order)
    let key : (J → Pad (Positions v)) ≃ RegisterKeys v (R.originalCCZForestOutsideCount (lam := lam) (C := C) member j node) :=
      Equiv.arrowCongr (R.originalCCZForestSlotsIndex J) (Equiv.refl _)
    (∀ x : Qubits ambient, ξ (ambientPacketBasis all x).2 = (∏ i : Root R, retired i x) * blank x) →
    nativePlainMass φ = 1 ∧ ∀ a x,
      pureNodeOutside R member j node L seed hSlots clear order fresh retired blank a x =
        (packetBankPadMatrix R.π (key a) *ᵥ φ) (ambientPacketBasis out x).1 * ξ (ambientPacketBasis all x).2 :=
  pureNodeOutside_uniform_of_recorded R member j node L seed hSlots
    (replayBlock_place_eq L geometry hSlots) (replayBlock_recordedAux L geometry hSlots)
    clear order fresh retired blank leaf hClear code hOrder place hPlace hFresh

end

end QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily
