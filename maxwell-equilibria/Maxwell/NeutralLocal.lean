import Maxwell.Local

open Set InnerProductSpace
open scoped BigOperators Gradient RealInnerProductSpace

namespace Maxwell

noncomputable section

private theorem unique_negative_normalization {q : Fin 3 → ℝ}
    (hq : ∀ i, q i ≠ 0) (hneg : ∃! i, q i < 0) :
    ∃ σ : Equiv.Perm (Fin 3), q (σ 0) < 0 ∧ 0 < q (σ 1) ∧ 0 < q (σ 2) := by
  obtain ⟨i, hi, hu⟩ := hneg
  let σ := Equiv.swap 0 i
  have hσ : σ 0 = i := Equiv.swap_apply_left _ _
  have hpos (j : Fin 3) (hj : j ≠ 0) : 0 < q (σ j) := by
    apply lt_of_le_of_ne _ (Ne.symm (hq _))
    by_contra! hn
    exact hj (σ.injective ((hu _ hn).trans hσ.symm))
  exact ⟨σ, by rwa [hσ], hpos 1 (by decide), hpos 2 (by decide)⟩

private theorem neutral_sign_cases {q : Fin 3 → ℝ} (hq : ∀ i, q i ≠ 0)
    (hQ : ∑ i, q i = 0) : (∃! i, q i < 0) ∨ (∃! i, 0 < q i) := by
  have hidx (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> decide
  rw [Fin.sum_univ_three] at hQ
  rcases lt_or_gt_of_ne (hq 0) with h0 | h0 <;>
    rcases lt_or_gt_of_ne (hq 1) with h1 | h1 <;>
    rcases lt_or_gt_of_ne (hq 2) with h2 | h2
  · exfalso; linarith only [hQ,h0,h1,h2]
  · exact Or.inr ⟨2,h2,by
      intro j hj
      rcases hidx j with rfl | rfl | rfl
      · exact (h0.not_gt hj).elim
      · exact (h1.not_gt hj).elim
      · rfl⟩
  · exact Or.inr ⟨1,h1,by
      intro j hj
      rcases hidx j with rfl | rfl | rfl
      · exact (h0.not_gt hj).elim
      · rfl
      · exact (h2.not_gt hj).elim⟩
  · exact Or.inl ⟨0,h0,by
      intro j hj
      rcases hidx j with rfl | rfl | rfl
      · rfl
      · exact (h1.not_gt hj).elim
      · exact (h2.not_gt hj).elim⟩
  · exact Or.inr ⟨0,h0,by
      intro j hj
      rcases hidx j with rfl | rfl | rfl
      · rfl
      · exact (h1.not_gt hj).elim
      · exact (h2.not_gt hj).elim⟩
  · exact Or.inl ⟨1,h1,by
      intro j hj
      rcases hidx j with rfl | rfl | rfl
      · exact (h0.not_gt hj).elim
      · rfl
      · exact (h2.not_gt hj).elim⟩
  · exact Or.inl ⟨2,h2,by
      intro j hj
      rcases hidx j with rfl | rfl | rfl
      · exact (h0.not_gt hj).elim
      · exact (h1.not_gt hj).elim
      · rfl⟩
  · exfalso; linarith only [hQ,h0,h1,h2]

private theorem potential_perm (q : Fin 3 → ℝ) (a : Fin 3 → Space)
    (σ : Equiv.Perm (Fin 3)) : potential (q ∘ σ) (a ∘ σ) = potential q a := by
  funext x
  exact Equiv.sum_comp σ (fun i => q i / dist x (a i))

private theorem hessian_neg_strength (q : Fin 3 → ℝ) (a : Fin 3 → Space) (x : Space) :
    potentialHessian (fun i => -q i) a x = -potentialHessian q a x := by
  unfold potentialHessian
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ext v
  simp only [neg_apply, sourceHessian_apply, mul_neg, neg_div,
    neg_mul, neg_smul]
  abel_nf

private theorem equilibrium_neg_strength {q : Fin 3 → ℝ} {a : Fin 3 → Space} {x : Space}
    (hx : Equilibrium q a x) : Equilibrium (fun i => -q i) a x := by
  refine ⟨hx.1, ?_⟩
  rw [(potential_gradient _ _ _ hx.1).gradient]
  have h := (potential_gradient q a x hx.1).gradient.symm.trans hx.2
  simpa only [neg_div, neg_smul, Finset.sum_neg_distrib, neg_neg, neg_zero] using congrArg Neg.neg h

private theorem normalized_neutral_data {q : Fin 3 → ℝ} {a : Fin 3 → Space} {x : Space}
    (ha : AffineIndependent ℝ a) (hq : ∀ i, q i ≠ 0) (hQ : ∑ i, q i = 0)
    (hx : Equilibrium q a x) (hneg : ∃! i, q i < 0) :
    (∃ v ∈ (affineSpan ℝ (range a)).direction, ⟪potentialHessian q a x v,v⟫ < 0) ∧
    0 < ∑ i, q i / ‖x-a i‖^3 := by
  obtain ⟨σ,h0,h1,h2⟩ := unique_negative_normalization hq hneg
  have hr : range (a ∘ σ) = range a := σ.surjective.range_comp _
  have hqr : potential (q ∘ σ) (a ∘ σ) = potential q a := potential_perm q a σ
  have hQ' : ∑ i, (q ∘ σ) i = 0 := (Equiv.sum_comp σ q).trans hQ
  have ha' : AffineIndependent ℝ (a ∘ σ) := ha.comp_embedding σ.toEmbedding
  have hx' : Equilibrium (q ∘ σ) (a ∘ σ) x := by simpa only [Equilibrium,hr,hqr] using hx
  obtain ⟨v,hv,hn⟩ := mixed_equilibrium_negative_tangent ha'
    h0 h1 h2 hQ'.ge hx'
  refine ⟨⟨v,by simpa only [hr] using hv,?_⟩,?_⟩
  · rw [hqr, hessian_eq_inner _ _ _ _ _ hx.1] at hn
    exact hn
  · have h := neutral_normal_coefficient_pos ha' h0 h1 h2 hQ' hx'
    rw [← Equiv.sum_comp σ (fun i => q i / ‖x-a i‖^3)]
    exact h

private theorem hessian_trace_on_plane {q : Fin 3 → ℝ} {a : Fin 3 → Space} {x : Space}
    (hx : x ∈ affineSpan ℝ (range a)) (hsite : x ∉ range a)
    (b : OrthonormalBasis (Fin 2) ℝ (affineSpan ℝ (range a)).direction) :
    (∑ j, ⟪potentialHessian q a x (b j) , (b j : Space)⟫) =
      ∑ i, q i / ‖x-a i‖^3 := by
  let D := (affineSpan ℝ (range a)).direction
  let z (i : Fin 3) : D := ⟨x-a i,tangent_displacement hx i⟩
  simp only [potentialHessian, sum_apply, sum_inner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hz : z i ≠ 0 := by
    intro h
    exact hsite ⟨i, (sub_eq_zero.mp (congrArg Subtype.val h)).symm⟩
  have h := planar_source_trace b (q i) hz
  simp_rw [sourceHessian_bilinear] at h ⊢
  exact h

private theorem hessian_sign_data {q : Fin 3 → ℝ} {a : Fin 3 → Space} {x : Space}
    (ha : AffineIndependent ℝ a) (hq : ∀ i, q i ≠ 0) (hQ : ∑ i, q i = 0)
    (hx : Equilibrium q a x) (hneg : ∃! i, q i < 0) :
    let D := (affineSpan ℝ (range a)).direction
    (∃ v ∈ D, ⟪potentialHessian q a x v,v⟫ < 0) ∧
    (∃ v ∈ D, 0 < ⟪potentialHessian q a x v,v⟫) ∧
    0 < ∑ i, q i / ‖x-a i‖^3 := by
  intro D
  obtain ⟨hn,ht⟩ := normalized_neutral_data ha hq hQ hx hneg
  have hp := (equilibrium_planar_and_barycentric ha hq hx).1
  have hd : Module.finrank ℝ D = 2 := by
    exact (congrArg (fun S : Submodule ℝ Space => Module.finrank ℝ S)
      (direction_affineSpan ℝ (range a))).trans (ha.finrank_vectorSpan (Fintype.card_fin 3))
  let b : OrthonormalBasis (Fin 2) ℝ D := hd ▸ stdOrthonormalBasis ℝ D
  refine ⟨hn, ?_, ht⟩
  by_contra! h
  have hsum := Finset.sum_nonpos (s := Finset.univ) fun j (_ : j ∈ Finset.univ) =>
    h (b j : Space) (b j).property
  exact ht.not_ge ((hessian_trace_on_plane hp hx.1 b) ▸ hsum)

private theorem hessian_symmetric (q : Fin 3 → ℝ) (a : Fin 3 → Space) (x v w : Space) :
    ⟪potentialHessian q a x v,w⟫ = ⟪potentialHessian q a x w,v⟫ := by
  simp only [potentialHessian, sum_apply, sum_inner, sourceHessian_bilinear]
  exact Finset.sum_congr rfl fun _ _ => by rw [real_inner_comm w v]; ring

private theorem quadratic_smul (L : Space →L[ℝ] Space) (t : ℝ) (v : Space) :
    ⟪L (t • v), t • v⟫ = t^2 * ⟪L v,v⟫ := by
  rw [map_smul, real_inner_smul_left, real_inner_smul_right]
  ring

private theorem quadratic_add_of_orthogonal (L : Space →L[ℝ] Space) (v w : Space)
    (h₁ : ⟪L v,w⟫ = 0) (h₂ : ⟪L w,v⟫ = 0) :
    ⟪L (v+w),v+w⟫ = ⟪L v,v⟫ + ⟪L w,w⟫ := by
  simp [map_add,inner_add_left,inner_add_right,h₁,h₂]

private theorem span_sign (L : Space →L[ℝ] Space) {v : Space} {k : ℝ}
    (h : 0 < k * ⟪L v,v⟫) :
    ∀ w ∈ (ℝ ∙ v : Submodule ℝ Space), w ≠ 0 → 0 < k * ⟪L w,w⟫ := by
  intro w hw hn
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hw
  have ht : t ≠ 0 := by rintro rfl; exact hn (zero_smul _ _)
  rw [quadratic_smul, mul_left_comm]
  exact mul_pos (sq_pos_of_ne_zero ht) h

private theorem sign_disjoint {L : Space →L[ℝ] Space} {S T : Submodule ℝ Space}
    (hS : ∀ v ∈ S, v ≠ 0 → ⟪L v,v⟫ < 0)
    (hT : ∀ v ∈ T, v ≠ 0 → 0 ≤ ⟪L v,v⟫) : Disjoint S T := by
  rw [Submodule.disjoint_def]
  intro v hv hw
  by_contra hn
  exact (hS v hv hn).not_ge (hT v hw hn)

private theorem dim_sum_le {S T D : Submodule ℝ Space} (hS : S ≤ D) (hT : T ≤ D)
    (h : Disjoint S T) : Module.finrank ℝ S + Module.finrank ℝ T ≤ Module.finrank ℝ D := by
  rw [← Submodule.finrank_sup_add_finrank_inf_eq, h.eq_bot, finrank_bot, add_zero]
  exact Submodule.finrank_mono (sup_le hS hT)

/-- An indefinite symmetric Hessian preserving a plane is injective on that plane. -/
private theorem tangent_kernel {q : Fin 3 → ℝ} {a : Fin 3 → Space} {x : Space}
    (hD : Module.finrank ℝ (affineSpan ℝ (range a)).direction = 2)
    (hn : ∃ v ∈ (affineSpan ℝ (range a)).direction, ⟪potentialHessian q a x v,v⟫ < 0)
    (ht : ∃ v ∈ (affineSpan ℝ (range a)).direction, 0 < ⟪potentialHessian q a x v,v⟫) :
    ∀ v ∈ (affineSpan ℝ (range a)).direction, potentialHessian q a x v = 0 → v = 0 := by
  let D := (affineSpan ℝ (range a)).direction
  let L := potentialHessian q a x
  obtain ⟨u,hu,hn⟩ := hn
  obtain ⟨w,hw,ht⟩ := ht
  have hu0 : u ≠ 0 := by rintro rfl; simp at hn
  have hw0 : w ≠ 0 := by rintro rfl; simp at ht
  let U : Submodule ℝ Space := ℝ ∙ u
  let W : Submodule ℝ Space := ℝ ∙ w
  let K := L.ker ⊓ D
  have hU : U ≤ D := (Submodule.span_singleton_le_iff_mem _ _).mpr hu
  have hW : W ≤ D := (Submodule.span_singleton_le_iff_mem _ _).mpr hw
  have hu1 : Module.finrank ℝ U = 1 := finrank_span_singleton hu0
  have hw1 : Module.finrank ℝ W = 1 := finrank_span_singleton hw0
  have hneg (v : Space) (hv : v ∈ U) (h0 : v ≠ 0) : ⟪L v,v⟫ < 0 := by
    simpa using span_sign L (k := -1) (by simpa using hn) v hv h0
  have hpos (v : Space) (hv : v ∈ W) (h0 : v ≠ 0) : 0 < ⟪L v,v⟫ := by
    simpa using span_sign L (k := 1) (by simpa using ht) v hv h0
  have hUK : Disjoint U K := sign_disjoint hneg fun v hv _ => by
    have hk : L v = 0 := hv.1
    simp [hk]
  have hnonpos (v : Space) (hv : v ∈ U ⊔ K) (h0 : v ≠ 0) : ⟪L v,v⟫ ≤ 0 := by
    obtain ⟨s,hs,t,ht,rfl⟩ := Submodule.mem_sup.mp hv
    have hk : L t = 0 := ht.1
    have hst : ⟪L s,t⟫ = 0 := by rw [hessian_symmetric q a x s t, hk,inner_zero_left]
    rw [quadratic_add_of_orthogonal L s t hst (by simp [hk]), hk,inner_zero_left,add_zero]
    by_cases he : s = 0
    · simp [he]
    · exact (hneg _ hs he).le
  have hWUK : Disjoint W (U ⊔ K) := by
    rw [Submodule.disjoint_def]
    intro v hv hv'
    by_contra h0
    exact (hpos v hv h0).not_ge (hnonpos v hv' h0)
  have hdim := dim_sum_le hW (sup_le hU (inf_le_right : K ≤ D)) hWUK
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq U K
  rw [hUK.eq_bot,finrank_bot,add_zero,hu1] at hsum
  rw [hw1,hsum,hD] at hdim
  have hK : K = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  intro v hv hv0
  have hvK : v ∈ K := ⟨hv0,hv⟩
  simpa [hK] using hvK

/-- The sum of a definite tangent line and a normal space of the same sign is definite. -/
private theorem tangent_normal_sign {q : Fin 3 → ℝ} {a : Fin 3 → Space} {x : Space}
    (hp : x ∈ affineSpan ℝ (range a)) {k : ℝ} {u : Space}
    (hu : u ∈ (affineSpan ℝ (range a)).direction)
    (h : 0 < k * ⟪potentialHessian q a x u,u⟫)
    (hc : 0 < k * (-(∑ i, q i / ‖x-a i‖^3))) :
    let D := (affineSpan ℝ (range a)).direction
    ∀ v ∈ (ℝ ∙ u : Submodule ℝ Space) ⊔ Dᗮ, v ≠ 0 →
      0 < k * ⟪potentialHessian q a x v,v⟫ := by
  intro D v hv h0
  let L := potentialHessian q a x
  obtain ⟨s,hs,t,ht,rfl⟩ := Submodule.mem_sup.mp hv
  have hsD : s ∈ D := ((Submodule.span_singleton_le_iff_mem _ _).mpr hu) hs
  have hst : ⟪L s,t⟫ = 0 :=
    (Submodule.mem_orthogonal _ _).mp ht _ (potentialHessian_tangent q hp hsD)
  have hts : ⟪L t,s⟫ = 0 := (hessian_symmetric q a x t s).trans hst
  have htq : k * ⟪L t,t⟫ = (k * (-(∑ i, q i / ‖x-a i‖^3))) * ‖t‖^2 := by
    dsimp only [L]
    rw [potentialHessian_normal q hp ht,real_inner_smul_left,real_inner_self_eq_norm_sq,mul_assoc]
  rw [quadratic_add_of_orthogonal _ s t hst hts, mul_add, htq]
  by_cases he : s = 0
  · have ht0 : t ≠ 0 := by simpa [he] using h0
    simpa [he] using mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr ht0))
  · exact add_pos_of_pos_of_nonneg (span_sign L h s hs he) (mul_nonneg hc.le (sq_nonneg _))

private theorem morse_index_of_definite_subspaces {q : Fin 3 → ℝ} {a : Fin 3 → Space} {x : Space}
    (hx : x ∉ range a) {S T : Submodule ℝ Space} {n : ℕ}
    (hS : Module.finrank ℝ S = n)
    (hST : Module.finrank ℝ S + Module.finrank ℝ T = 3)
    (hn : ∀ v ∈ S, v ≠ 0 → ⟪potentialHessian q a x v,v⟫ < 0)
    (hp : ∀ v ∈ T, v ≠ 0 → 0 < ⟪potentialHessian q a x v,v⟫) :
    HessianMorseIndex (potential q a) x n := by
  refine ⟨⟨S,hS,?_⟩,?_⟩
  · intro v hv h0
    rw [hessian_eq_inner _ _ _ _ _ hx]
    exact hn v hv h0
  · rintro m ⟨U,hU,hu⟩
    have h := sign_disjoint (S := U) (T := T)
      (by simpa only [hessian_eq_inner _ _ _ _ _ hx] using hu) (fun v hv h0 => (hp v hv h0).le)
    have hb := Submodule.finrank_add_finrank_le_of_disjoint h
    rw [show Module.finrank ℝ Space = 3 by simp [Space]] at hb
    omega

private theorem hessian_signature {q : Fin 3 → ℝ} {a : Fin 3 → Space} {x : Space}
    (hsite : x ∉ range a) (hp : x ∈ affineSpan ℝ (range a))
    (hd : Module.finrank ℝ (affineSpan ℝ (range a)).direction = 2)
    (hn : ∃ v ∈ (affineSpan ℝ (range a)).direction, ⟪potentialHessian q a x v,v⟫ < 0)
    (ht : ∃ v ∈ (affineSpan ℝ (range a)).direction, 0 < ⟪potentialHessian q a x v,v⟫) :
    (0 < ∑ i, q i / ‖x-a i‖^3 → HessianMorseIndex (potential q a) x 2) ∧
    ((∑ i, q i / ‖x-a i‖^3) < 0 → HessianMorseIndex (potential q a) x 1) := by
  let D := (affineSpan ℝ (range a)).direction
  let L := potentialHessian q a x
  obtain ⟨u,hu,hn⟩ := hn
  obtain ⟨v,hv,ht⟩ := ht
  have hu0 : u ≠ 0 := by rintro rfl; simp at hn
  have hv0 : v ≠ 0 := by rintro rfl; simp at ht
  let U : Submodule ℝ Space := ℝ ∙ u
  let W : Submodule ℝ Space := ℝ ∙ v
  have hU : U ≤ D := (Submodule.span_singleton_le_iff_mem _ _).mpr hu
  have hW : W ≤ D := (Submodule.span_singleton_le_iff_mem _ _).mpr hv
  have hu1 : Module.finrank ℝ U = 1 := finrank_span_singleton hu0
  have hv1 : Module.finrank ℝ W = 1 := finrank_span_singleton hv0
  have hn1 : Module.finrank ℝ Dᗮ = 1 := by
    have he := D.finrank_add_finrank_orthogonal
    rw [hd, show Module.finrank ℝ Space = 3 by simp [Space]] at he
    omega
  have hdim (S : Submodule ℝ Space) (hS : S ≤ D) (h1 : Module.finrank ℝ S = 1) :
      Module.finrank ℝ (S ⊔ Dᗮ : Submodule ℝ Space) = 2 := by
    have hdj := D.orthogonal_disjoint.mono_left hS
    rw [← Nat.add_zero (Module.finrank ℝ (S ⊔ Dᗮ : Submodule ℝ Space)),
      ← finrank_bot (R := ℝ) (M := Space), ← hdj.eq_bot,
      Submodule.finrank_sup_add_finrank_inf_eq, h1,hn1]
  constructor
  · intro hc
    apply morse_index_of_definite_subspaces hsite (S := U ⊔ Dᗮ) (T := W)
      (hdim U hU hu1) (by rw [hdim U hU hu1,hv1])
    · intro y hy h0
      simpa using tangent_normal_sign hp (k := -1) hu
        (by simpa using hn) (by simpa using hc) y hy h0
    · intro y hy h0
      simpa using span_sign L (k := 1) (by simpa using ht) y hy h0
  · intro hc
    apply morse_index_of_definite_subspaces hsite (S := U) (T := W ⊔ Dᗮ)
      hu1 (by rw [hdim W hW hv1,hu1])
    · intro y hy h0
      simpa using span_sign L (k := -1) (by simpa using hn) y hy h0
    · intro y hy h0
      simpa using tangent_normal_sign hp (k := 1) hv
        (by simpa using ht) (by simpa using hc) y hy h0

theorem neutral_equilibrium_classification {q : Fin 3 → ℝ} {a : Fin 3 → Space}
    (ha : AffineIndependent ℝ a) (hq : ∀ i, q i ≠ 0) (hQ : ∑ i, q i = 0)
    {x : Space} (hx : Equilibrium q a x) :
    let D := (affineSpan ℝ (range a)).direction
    x ∈ affineSpan ℝ (range a) ∧
      NondegenerateWithinAt (potential q a) x D ∧
      HessianSaddleWithin (potential q a) x D ∧
      NondegenerateAt (potential q a) x ∧ HessianSaddleWithin (potential q a) x ⊤ ∧
      ((∃! i, q i < 0) → HessianMorseIndex (potential q a) x 2) ∧
      ((∃! i, 0 < q i) → HessianMorseIndex (potential q a) x 1) := by
  intro D
  let L := potentialHessian q a x
  let c := ∑ i, q i / ‖x-a i‖^3
  have hp := (equilibrium_planar_and_barycentric ha hq hx).1
  have hd : Module.finrank ℝ D = 2 := by
    exact (congrArg (fun S : Submodule ℝ Space => Module.finrank ℝ S)
      (direction_affineSpan ℝ (range a))).trans (ha.finrank_vectorSpan (Fintype.card_fin 3))
  have hneg (h : ∃! i, q i < 0) := hessian_sign_data ha hq hQ hx h
  have hpos (h : ∃! i, 0 < q i) :
      (∃ v ∈ D, ⟪L v,v⟫ < 0) ∧ (∃ v ∈ D, 0 < ⟪L v,v⟫) ∧ c < 0 := by
    have hq' (i : Fin 3) : -q i ≠ 0 := neg_ne_zero.mpr (hq i)
    have hQ' : ∑ i, -q i = 0 := by rw [Finset.sum_neg_distrib,hQ,neg_zero]
    have h' : ∃! i, -q i < 0 := by simpa only [neg_lt_zero] using h
    have hh := hessian_sign_data ha hq' hQ' (equilibrium_neg_strength hx) h'
    simp only [hessian_neg_strength, neg_apply,inner_neg_left,
      Left.neg_neg_iff, Left.neg_pos_iff, neg_div, Finset.sum_neg_distrib] at hh
    exact ⟨hh.2.1,hh.1,hh.2.2⟩
  have signs : (∃ v ∈ D, ⟪L v,v⟫ < 0) ∧ (∃ v ∈ D, 0 < ⟪L v,v⟫) ∧ c ≠ 0 := by
    rcases neutral_sign_cases hq hQ with hn | hP
    · exact ⟨(hneg hn).1,(hneg hn).2.1,(hneg hn).2.2.ne'⟩
    · exact ⟨(hpos hP).1,(hpos hP).2.1,(hpos hP).2.2.ne⟩
  have hker := tangent_kernel hd signs.1 signs.2.1
  have hamb (v : Space) (hv : L v = 0) : v = 0 := by
    have hm : v ∈ D ⊔ Dᗮ := by rw [D.isCompl_orthogonal.sup_eq_top]; trivial
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hm
    have hyD : L y ∈ D := potentialHessian_tangent q hp hy
    have hzN : L z ∈ Dᗮ := by
      rw [potentialHessian_normal q hp hz]
      exact Submodule.smul_mem _ _ hz
    rw [map_add, add_eq_zero_iff_eq_neg] at hv
    have hyN : L y ∈ Dᗮ := hv ▸ Submodule.neg_mem _ hzN
    have hy0 : L y = 0 := Submodule.disjoint_def.mp D.orthogonal_disjoint _ hyD hyN
    rw [hy0, zero_eq_neg, potentialHessian_normal q hp hz] at hv
    have hz0 : z = 0 := (smul_eq_zero.mp hv).resolve_left (neg_ne_zero.mpr signs.2.2)
    simp [hker y hy hy0,hz0]
  have hsign := hessian_signature hx.1 hp hd signs.1 signs.2.1
  have hs : HessianSaddleWithin (potential q a) x D := by
    simpa only [HessianSaddleWithin,hessian_eq_inner _ _ _ _ _ hx.1] using
      And.intro signs.1 signs.2.1
  refine ⟨hp,?_,hs,?_,?_,fun h => hsign.1 (hneg h).2.2,fun h => hsign.2 (hpos h).2.2⟩
  · intro v hv h0
    refine ⟨L v,potentialHessian_tangent q hp hv,?_⟩
    rw [hessian_eq_inner _ _ _ _ _ hx.1,real_inner_self_eq_norm_sq]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr fun e => h0 (hker v hv e))
  · intro v h0
    refine ⟨L v,?_⟩
    rw [hessian_eq_inner _ _ _ _ _ hx.1,real_inner_self_eq_norm_sq]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr fun e => h0 (hamb v e))
  · obtain ⟨⟨u,_,hu⟩,⟨v,_,hv⟩⟩ := hs
    exact ⟨⟨u,Submodule.mem_top,hu⟩,⟨v,Submodule.mem_top,hv⟩⟩

end
end Maxwell
