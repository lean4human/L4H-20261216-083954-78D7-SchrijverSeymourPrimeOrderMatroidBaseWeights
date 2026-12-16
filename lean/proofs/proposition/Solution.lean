import Mathlib
import Target

open scoped Matroid Pointwise

theorem primeWeightExchange369 {E : Type*} {M : Matroid E} {B X : Set E}
    (hB : M.IsBase B) {e : E} (he : e ∈ B) (hX : X ⊆ M.E)
    (hclosure : e ∈ M.closure X) :
    ∃ f ∈ X, f ∉ B \ {e} ∧ M.IsBase (insert f (B \ {e})) := by
  have hnot : e ∉ M.closure (B \ {e}) := hB.indep.notMem_closure_sdiff_of_mem he
  obtain ⟨f,hf,hfnot⟩ : ∃ f ∈ X, f ∉ M.closure (B \ {e}) := by
    by_contra! h
    have hx : X ⊆ M.closure (B \ {e}) := h
    apply hnot
    have hsub := M.closure_subset_closure hx
    simpa using hsub hclosure
  refine ⟨f,hf,fun hfB => hfnot (M.mem_closure_of_mem' hfB (hX hf)),?_⟩
  exact hB.exchange_base_of_notMem_closure he hfnot (hX hf)

theorem rankContractSingleton369 {E : Type*} [Finite E] (M : Matroid E)
    {f : E} (hf : M.Indep {f}) (X : Set E) :
    (M ／ {f}).eRk X + 1 = M.eRk (insert f X) := by
  obtain ⟨B,hB⟩ := (M ／ {f}).exists_isBasis' X
  have hBG : B ⊆ (M ／ {f}).E := hB.indep.subset_ground
  have hfB : f ∉ B := fun h => (M.contract_ground {f} ▸ hBG h).2 (by simp)
  have hXeq : X ∩ (M ／ {f}).E ∪ {f} = insert f X ∩ M.E := by
    rw [M.contract_ground]
    ext e
    have hfg : f ∈ M.E := hf.subset_ground (by simp)
    by_cases he : e = f
    · subst e
      simp [hfg]
    · simp [he]
  have h := hf.union_isBasis_union_of_contract_isBasis hB.isBasis_inter_ground
  rw [hXeq, ← Matroid.isBasis'_iff_isBasis_inter_ground, Set.union_singleton] at h
  rw [hB.eRk_eq_encard, h.eRk_eq_encard, Set.encard_insert_of_notMem hfB]

open Classical in
theorem primeContractRankSum369 {p : ℕ} [NeZero p] {E : Type} [Finite E]
    (M : Matroid E) (w : E → ZMod p) {f : E} (hf : M.Indep {f}) :
    let I := (Finset.univ : Finset (ZMod p)).filter (fun g => f ∈ M.closure (w ⁻¹' {g}))
    primeRanks369 (M ／ {f}) w + I.card = primeRanks369 M w := by
  classical
  intro I
  have he : ∀ g : ZMod p,
      ((M ／ {f}).eRk (w ⁻¹' {g})).toNat + (if f ∈ M.closure (w ⁻¹' {g}) then 1 else 0) =
        (M.eRk (w ⁻¹' {g})).toNat := by
    intro g
    let X := w ⁻¹' ({g} : Set (ZMod p))
    have h := congrArg ENat.toNat (rankContractSingleton369 M hf X)
    rw [ENat.toNat_add (((M ／ {f}).isRkFinite_set X).eRk_lt_top.ne) (by simp)] at h
    change ((M ／ {f}).eRk X).toNat + 1 = (M.eRk (insert f X)).toNat at h
    change ((M ／ {f}).eRk X).toNat + (if f ∈ M.closure X then 1 else 0) = (M.eRk X).toNat
    by_cases hc : f ∈ M.closure X
    · have hr : M.eRk (insert f X) = M.eRk X := by
        rw [← M.eRk_insert_closure_eq, Set.insert_eq_of_mem hc, M.eRk_closure_eq]
      simpa [hc, hr] using h
    · have hfg := hf.subset_ground (Set.mem_singleton f)
      have hr := Matroid.eRk_insert_eq_add_one (M := M) (X := X) ⟨hfg,hc⟩
      rw [hr, ENat.toNat_add (M.isRkFinite_set X).eRk_lt_top.ne (by simp)] at h
      have heq : ((M ／ {f}).eRk X).toNat = (M.eRk X).toNat := by simpa using h
      simp [hc,heq]
  have hcard : I.card = ∑ g : ZMod p, if f ∈ M.closure (w ⁻¹' {g}) then 1 else 0 := by
    simp [I]
  unfold primeRanks369
  rw [hcard, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun g _ => he g

theorem primeWeightTranslateSubset369 {p : ℕ} {E : Type} [DecidableEq E]
    (M : Matroid E) (w : E → ZMod p) {f : E} (hf : M.Indep {f})
    {x g : ZMod p} (hx : x ∈ primeSums369 (M ／ {f}) w)
    (hg : f ∈ M.closure (w ⁻¹' {g})) :
    x + g ∈ primeSums369 M w := by
  obtain ⟨B,hB,hBx⟩ := hx
  obtain ⟨hbase,hdis⟩ := hf.contract_isBase_iff.mp hB
  have hnot : f ∉ B := fun hfB => Set.disjoint_left.mp hdis hfB (by simp)
  have hB' : M.IsBase (↑(insert f B) : Set E) := by simpa using hbase
  have hclosure : f ∈ M.closure ((w ⁻¹' {g}) ∩ M.E) := by simpa using hg
  obtain ⟨e,he,hnotMem,hbase'⟩ := primeWeightExchange369 hB'
    (Finset.mem_insert_self f B) Set.inter_subset_right hclosure
  have heq : (↑(insert f B) : Set E) \ {f} = B := by
    rw [Finset.coe_insert]
    ext b
    by_cases hb : b = f
    · subst b
      simp [hnot]
    · simp [hb]
  rw [heq] at hnotMem hbase'
  refine ⟨insert e B, by simpa using hbase',?_⟩
  have hw : w e = g := he.1
  rw [Finset.sum_insert hnotMem,hBx,hw,add_comm]

theorem primeSumsNonempty369 {p : ℕ} {E : Type} [Finite E]
    (M : Matroid E) (w : E → ZMod p) : (primeSums369 M w).Nonempty := by
  classical
  obtain ⟨B,hB⟩ := M.exists_isBase
  let C := (Set.toFinite B).toFinset
  exact ⟨∑ b ∈ C, w b, C, by simpa [C] using hB, rfl⟩

theorem primeWeightBoundOfRank369 {p : ℕ} [NeZero p] (hp : p.Prime)
    {E : Type} [Finite E] (w : E → ZMod p) :
    ∀ r : ℕ, ∀ M : Matroid E, M.eRank.toNat = r →
      min p (primeRanks369 M w + 1 - r) ≤ (primeSums369 M w).ncard := by
  classical
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro M hr
    by_cases hr0 : r = 0
    · have hsum : primeRanks369 M w = 0 := by
        unfold primeRanks369
        apply Finset.sum_eq_zero
        intro g _
        have hm := ENat.toNat_le_toNat (M.eRk_le_eRank (w ⁻¹' {g}))
          ((M.eRank_ne_top_iff).mpr inferInstance)
        omega
      have hpos : 0 < (primeSums369 M w).ncard := (primeSumsNonempty369 M w).ncard_pos
      rw [hsum, hr0]
      exact (min_le_right _ _).trans (by omega)
    · obtain ⟨B,hB⟩ := M.exists_isBase
      have hBcard : B.ncard = r := (congrArg ENat.toNat hB.encard_eq_eRank).trans hr
      have hBn : B.Nonempty := (Set.ncard_pos (Set.toFinite B)).mp (by omega : 0 < B.ncard)
      obtain ⟨f,hfB⟩ := hBn
      have hf : M.Indep {f} := hB.indep.subset (Set.singleton_subset_iff.mpr hfB)
      let D := M ／ {f}
      have hd : D.eRank.toNat + 1 = r := by
        have h := rankContractSingleton369 M hf Set.univ
        rw [Set.insert_eq_of_mem (Set.mem_univ f), Matroid.eRk_univ_eq, Matroid.eRk_univ_eq] at h
        have hh := congrArg ENat.toNat h
        rw [ENat.toNat_add ((D.eRank_ne_top_iff).mpr inferInstance) (by simp)] at hh
        exact hh.trans hr
      let I : Finset (ZMod p) := Finset.univ.filter (fun g => f ∈ M.closure (w ⁻¹' {g}))
      let A := (Set.toFinite (primeSums369 D w)).toFinset
      let S := (Set.toFinite (primeSums369 M w)).toFinset
      have hI : I.Nonempty := ⟨w f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        M.mem_closure_of_mem' rfl (hf.subset_ground (Set.mem_singleton f))⟩⟩
      have hA : A.Nonempty := by simpa [A] using primeSumsNonempty369 D w
      have hsub : A + I ⊆ S := by
        intro z hz
        obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp hz
        change a + b ∈ (Set.toFinite (primeSums369 M w)).toFinset
        rw [Set.Finite.mem_toFinset]
        have ha' : a ∈ primeSums369 D w := by simpa [A] using ha
        exact primeWeightTranslateSubset369 M w hf ha' (Finset.mem_filter.mp hb).2
      have hcd := (ZMod.cauchy_davenport hp hA hI).trans (Finset.card_le_card hsub)
      have hrankSum : primeRanks369 D w + I.card = primeRanks369 M w :=
        primeContractRankSum369 M w hf
      have hprev := ih D.eRank.toNat (by omega) D rfl
      have haCard : A.card = (primeSums369 D w).ncard :=
        (Set.ncard_eq_toFinset_card _).symm
      have hsCard : S.card = (primeSums369 M w).ncard :=
        (Set.ncard_eq_toFinset_card _).symm
      rw [← haCard] at hprev
      rw [← hsCard]
      have hiPos : 0 < I.card := hI.card_pos
      have hmin : min p (primeRanks369 M w + 1 - r) ≤ min p (A.card + I.card - 1) := by
        by_cases hsmall : p ≤ primeRanks369 D w + 1 - D.eRank.toNat
        · rw [min_eq_left hsmall] at hprev
          exact le_min (min_le_left _ _) (by omega)
        · rw [min_eq_right (by omega)] at hprev
          exact le_min (min_le_left _ _) ((min_le_right _ _).trans (by omega))
      exact hmin.trans hcd

theorem wishpool_solution : wishpool_target_prop := by
  intro p _ hp E _ M _ w
  exact primeWeightBoundOfRank369 hp w M.eRank.toNat M rfl
