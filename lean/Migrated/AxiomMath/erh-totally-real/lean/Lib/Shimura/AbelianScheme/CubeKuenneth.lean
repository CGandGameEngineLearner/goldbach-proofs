import Lib.Shimura.AbelianScheme.CubePerfAndSeesaw

/-!
# Čech `H¹` Künneth injectivity on products over a field

Proves that a Čech 1-cocycle for `𝒪_{X ×_K Y}` on a product of separated quasi-compact schemes
over a field `K` with `Γ(X, ⊤) = K = Γ(Y, ⊤)` and rational points `x₀`, `y₀` is a coboundary as
soon as its restrictions to `X × {y₀}` and `{x₀} × Y` are coboundaries.

## Main result

* `New.CubePerf.kuenneth_injective`: injectivity of `H¹(X ×_K Y, 𝒪) → H¹(X, 𝒪) ⊕ H¹(Y, 𝒪)`.

## Next consumer

Consumed by `CubeSmallExt.lean` (`exists_gen_of_small_extension` → `triv_basicOpen_of_triv_fibre` →
`CubeFromPerf.lean` → `CubeLaw.lean`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry TopologicalSpace TensorProduct

namespace New.CubePerf.KuennethOne

section CechHelpers

variable {Z : Scheme.{0}}

private lemma appLE_rs {T : Scheme.{0}} (f : T ⟶ Z) {U V : Z.Opens} (h : U ≤ V) {N : T.Opens}
    (e : N ≤ f ⁻¹ᵁ U) (x : Γ(Z, V)) :
    (f.appLE U N e).hom (rs Z h x) = (f.appLE V N (e.trans (f.preimage_mono h))).hom x := by
  unfold rs
  rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE]

private lemma rs_appLE {T : Scheme.{0}} (f : T ⟶ Z) {U : Z.Opens} {N M : T.Opens} (h : M ≤ N)
    (e : N ≤ f ⁻¹ᵁ U) (x : Γ(Z, U)) :
    rs T h ((f.appLE U N e).hom x) = (f.appLE U M (h.trans e)).hom x := by
  unfold rs
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map]

private lemma glue {J : Type} (O : Z.Opens) (W : J → Z.Opens) (hW : ∀ j, W j ≤ O) (hc : O ≤ iSup W)
    (sf : ∀ j, Γ(Z, W j))
    (h : ∀ j k, rs Z (inf_le_left : W j ⊓ W k ≤ W j) (sf j) = rs Z inf_le_right (sf k)) :
    ∃ s : Γ(Z, O), ∀ j, rs Z (hW j) s = sf j := by
  obtain ⟨s, hs, -⟩ := Z.sheaf.existsUnique_gluing' W O (fun j ↦ homOfLE (hW j)) hc sf h
  exact ⟨s, hs⟩

private lemma loc {J : Type} {N : Z.Opens} (W : J → Z.Opens) (hc : N ≤ iSup W) (x y : Γ(Z, N))
    (h : ∀ j, rs Z (inf_le_left : N ⊓ W j ≤ N) x = rs Z inf_le_left y) : x = y := by
  refine Z.sheaf.eq_of_locally_eq' (fun j ↦ N ⊓ W j) N (fun _ ↦ homOfLE inf_le_left) ?_ x y h
  rw [← inf_iSup_eq]
  exact le_inf le_rfl hc

variable {I : Type} (V : I → Z.Opens) (φ : ∀ a b, Γ(Z, V a ⊓ V b))

private def IsCocycle : Prop :=
  ∀ a b d (N : Z.Opens) (ha : N ≤ V a) (hb : N ≤ V b) (hd : N ≤ V d),
    rs Z (le_inf ha hb) (φ a b) + rs Z (le_inf hb hd) (φ b d) = rs Z (le_inf ha hd) (φ a d)

private def Splits (O : Z.Opens) (ψ : ∀ a, Γ(Z, O ⊓ V a)) : Prop :=
  ∀ a b (N : Z.Opens) (hO : N ≤ O) (ha : N ≤ V a) (hb : N ≤ V b),
    rs Z (le_inf ha hb) (φ a b) = rs Z (le_inf hO ha) (ψ a) - rs Z (le_inf hO hb) (ψ b)

private def IsDiff {O O' P : Z.Opens} (ψ : ∀ a, Γ(Z, O ⊓ V a)) (ψ' : ∀ a, Γ(Z, O' ⊓ V a))
    (hO : P ≤ O) (hO' : P ≤ O') (c : Γ(Z, P)) : Prop :=
  ∀ a (M : Z.Opens) (hM : M ≤ P) (ha : M ≤ V a),
    rs Z hM c = rs Z (le_inf (hM.trans hO) ha) (ψ a) - rs Z (le_inf (hM.trans hO') ha) (ψ' a)

variable {V φ}

private lemma exists_isDiff (hV : ⨆ a, V a = ⊤) {O O' P : Z.Opens} {ψ : ∀ a, Γ(Z, O ⊓ V a)}
    {ψ' : ∀ a, Γ(Z, O' ⊓ V a)} (h : Splits V φ O ψ) (h' : Splits V φ O' ψ')
    (hO : P ≤ O) (hO' : P ≤ O') : ∃ c : Γ(Z, P), IsDiff V ψ ψ' hO hO' c := by
  obtain ⟨c, hc⟩ := glue P (fun a ↦ P ⊓ V a) (fun _ ↦ inf_le_left)
    (by rw [← inf_iSup_eq, hV]; simp)
    (fun a ↦ rs Z (inf_le_inf_right _ hO) (ψ a) - rs Z (inf_le_inf_right _ hO') (ψ' a)) (by
      intro a b
      have hP : P ⊓ V a ⊓ (P ⊓ V b) ≤ P := inf_le_left.trans inf_le_left
      have ha : P ⊓ V a ⊓ (P ⊓ V b) ≤ V a := inf_le_left.trans inf_le_right
      have hb : P ⊓ V a ⊓ (P ⊓ V b) ≤ V b := inf_le_right.trans inf_le_right
      have e1 := h a b _ (hP.trans hO) ha hb
      have e2 := h' a b _ (hP.trans hO') ha hb
      simp only [map_sub, rs_rs]
      linear_combination e2 - e1)
  refine ⟨c, fun a M hM ha ↦ ?_⟩
  have := congrArg (rs Z (le_inf hM ha)) (hc a)
  simpa only [map_sub, rs_rs] using this

private lemma splits_glue {J : Type} (O : J → Z.Opens) (ψ : ∀ j a, Γ(Z, O j ⊓ V a))
    (h : ∀ j, Splits V φ (O j) (ψ j)) (g : ∀ j, Γ(Z, O j))
    (hg : ∀ j k a (M : Z.Opens) (hj : M ≤ O j) (hk : M ≤ O k) (ha : M ≤ V a),
      rs Z (le_inf hj ha) (ψ j a) - rs Z (le_inf hk ha) (ψ k a) = rs Z hj (g j) - rs Z hk (g k))
    (O₀ : Z.Opens) (hc : O₀ ≤ iSup O) : ∃ χ, Splits V φ O₀ χ := by
  have key : ∀ a, ∃ χ : Γ(Z, O₀ ⊓ V a), ∀ j,
      rs Z (inf_le_left : O₀ ⊓ V a ⊓ O j ≤ O₀ ⊓ V a) χ =
        rs Z (le_inf inf_le_right (inf_le_left.trans inf_le_right)) (ψ j a) -
          rs Z inf_le_right (g j) := by
    intro a
    refine glue (O₀ ⊓ V a) (fun j ↦ O₀ ⊓ V a ⊓ O j) (fun _ ↦ inf_le_left) ?_ _ ?_
    · rw [← inf_iSup_eq]
      exact le_inf le_rfl (inf_le_left.trans hc)
    · intro j k
      have e := hg j k a (O₀ ⊓ V a ⊓ O j ⊓ (O₀ ⊓ V a ⊓ O k)) (inf_le_left.trans inf_le_right)
        (inf_le_right.trans inf_le_right) (inf_le_left.trans (inf_le_left.trans inf_le_right))
      simp only [map_sub, rs_rs]
      linear_combination e
  choose χ hχ using key
  refine ⟨χ, fun a b N hO ha hb ↦ loc O (hO.trans hc) _ _ fun j ↦ ?_⟩
  have e1 := congrArg (rs Z (inf_le_inf_right (O j) (le_inf hO ha))) (hχ a j)
  have e2 := congrArg (rs Z (inf_le_inf_right (O j) (le_inf hO hb))) (hχ b j)
  have e3 := h j a b (N ⊓ O j) inf_le_right (inf_le_left.trans ha) (inf_le_left.trans hb)
  simp only [map_sub, rs_rs] at e1 e2 ⊢
  linear_combination e3 - e1 + e2

private lemma pull_coboundary (hV : ⨆ a, V a = ⊤) {T : Scheme.{0}} (f : T ⟶ Z)
    (ρ : ∀ a, Γ(T, f ⁻¹ᵁ V a))
    (hρ : ∀ a b, (f.app (V a ⊓ V b)).hom (φ a b) =
      rs T (f.preimage_mono inf_le_left) (ρ a) - rs T (f.preimage_mono inf_le_right) (ρ b))
    {J : Type} (O : J → Z.Opens) (ψ : ∀ j a, Γ(Z, O j ⊓ V a))
    (h : ∀ j, Splits V φ (O j) (ψ j)) (N : J → T.Opens) (hN : ∀ j, N j ≤ f ⁻¹ᵁ O j) :
    ∃ x : ∀ j, Γ(T, N j), ∀ j k (P : Z.Opens) (hj : P ≤ O j) (hk : P ≤ O k) (c : Γ(Z, P)),
      IsDiff V (ψ j) (ψ k) hj hk c → ∀ (M : T.Opens) (hMj : M ≤ N j) (hMk : M ≤ N k)
        (hM : M ≤ f ⁻¹ᵁ P), (f.appLE P M hM).hom c = rs T hMj (x j) - rs T hMk (x k) := by
  have hV' : ⨆ a, f ⁻¹ᵁ V a = ⊤ := by rw [← f.preimage_iSup, hV]; rfl
  let φ' : ∀ a b, Γ(T, f ⁻¹ᵁ V a ⊓ f ⁻¹ᵁ V b) := fun a b ↦
    (f.appLE (V a ⊓ V b) _ (by rw [f.preimage_inf])).hom (φ a b)
  let ρ' : ∀ a, Γ(T, ⊤ ⊓ f ⁻¹ᵁ V a) := fun a ↦ rs T inf_le_right (ρ a)
  have h1 : Splits (fun a ↦ f ⁻¹ᵁ V a) φ' ⊤ ρ' := by
    intro a b M _ ha hb
    have hM : M ≤ f ⁻¹ᵁ (V a ⊓ V b) := by rw [f.preimage_inf]; exact le_inf ha hb
    have := congrArg (rs T hM) (hρ a b)
    rw [f.app_eq_appLE] at this
    simpa only [φ', ρ', rs_appLE, rs_rs, map_sub] using this
  let ψ' : ∀ j a, Γ(T, N j ⊓ f ⁻¹ᵁ V a) := fun j a ↦
    (f.appLE (O j ⊓ V a) _ (by rw [f.preimage_inf]; exact inf_le_inf_right _ (hN j))).hom (ψ j a)
  have h2 : ∀ j, Splits (fun a ↦ f ⁻¹ᵁ V a) φ' (N j) (ψ' j) := by
    intro j a b M hj ha hb
    have hM : M ≤ f ⁻¹ᵁ (O j ⊓ (V a ⊓ V b)) := by
      rw [f.preimage_inf, f.preimage_inf]; exact le_inf (hj.trans (hN j)) (le_inf ha hb)
    have := congrArg (f.appLE _ M hM).hom (h j a b (O j ⊓ (V a ⊓ V b)) inf_le_left
      (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right))
    simpa only [φ', ψ', rs_appLE, appLE_rs, map_sub] using this
  choose x hx using fun j ↦ exists_isDiff hV' (h2 j) h1 le_rfl le_top
  refine ⟨x, fun j k P hj hk c hc M hMj hMk hM ↦ loc (fun a ↦ f ⁻¹ᵁ V a)
    (by rw [hV']; exact le_top) _ _ fun a ↦ ?_⟩
  have e1 := hx j a (M ⊓ f ⁻¹ᵁ V a) (inf_le_left.trans hMj) inf_le_right
  have e2 := hx k a (M ⊓ f ⁻¹ᵁ V a) (inf_le_left.trans hMk) inf_le_right
  have hM' : M ⊓ f ⁻¹ᵁ V a ≤ f ⁻¹ᵁ (P ⊓ V a) := by
    rw [f.preimage_inf]; exact inf_le_inf_right _ hM
  have e3 := congrArg (f.appLE _ _ hM').hom (hc a (P ⊓ V a) inf_le_left inf_le_right)
  simp only [ψ', ρ', rs_appLE, appLE_rs, map_sub, rs_rs] at e1 e2 e3 ⊢
  linear_combination e3 - e1 + e2

private lemma exists_splits_of_isAffineOpen (hV : ⨆ a, V a = ⊤) (hφ : IsCocycle V φ) {O : Z.Opens}
    (hO : IsAffineOpen O) : ∃ ψ, Splits V φ O ψ := by
  classical
  have h1 : ∀ x : O, ∃ (f : Γ(Z, O)) (a : I), Z.basicOpen f ≤ V a ∧ x.1 ∈ Z.basicOpen f := by
    intro x
    have : x.1 ∈ ⨆ a, V a := by rw [hV]; trivial
    obtain ⟨a, ha⟩ := Opens.mem_iSup.mp this
    obtain ⟨f, hf, hx⟩ := hO.exists_basicOpen_le ⟨x.1, ha⟩ x.2
    exact ⟨f, a, hf, hx⟩
  choose f₀ a₀ hfa₀ hx₀ using h1
  obtain ⟨s, hs⟩ := hO.isCompact.elim_finite_subcover (fun x : O ↦ (Z.basicOpen (f₀ x) : Set Z))
    (fun x ↦ (Z.basicOpen (f₀ x)).2) (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hx₀ _⟩)
  let f : s → Γ(Z, O) := fun k ↦ f₀ k.1
  let a : s → I := fun k ↦ a₀ k.1
  let D : s → Z.Opens := fun k ↦ Z.basicOpen (f k)
  have hDa : ∀ k, D k ≤ V (a k) := fun k ↦ hfa₀ k.1
  have hDO : ∀ k, D k ≤ O := fun k ↦ Z.basicOpen_le _
  have hcov : O ≤ iSup D := by
    intro x hx
    obtain ⟨k, hk, hxk⟩ := Set.mem_iUnion₂.mp (hs hx)
    exact Opens.mem_iSup.mpr ⟨⟨k, hk⟩, hxk⟩
  have hspan : Ideal.span (Set.range f) = ⊤ := by
    rw [← hO.self_le_iSup_basicOpen_iff]
    refine hcov.trans (iSup_le fun k ↦ ?_)
    exact le_iSup (fun g : Set.range f ↦ Z.basicOpen g.1) ⟨f k, k, rfl⟩
  have hDaff : ∀ k, IsAffineOpen (D k) := fun k ↦ hO.basicOpen _
  have hbo : ∀ (N : Z.Opens) (hN : N ≤ O) l, Z.basicOpen (rs Z hN (f l)) = N ⊓ D l :=
    fun N hN l ↦ Z.basicOpen_res _ _
  have h2 : ∀ k l, ∃ (n : ℕ) (u : Γ(Z, D k)), rs Z (inf_le_left : D k ⊓ D l ≤ D k) u =
      rs Z (inf_le_left.trans (hDO k)) (f l) ^ n *
        rs Z (inf_le_inf (hDa k) (hDa l)) (φ (a k) (a l)) := by
    intro k l
    have e := hbo (D k) (hDO k) l
    have hloc := (hDaff k).isLocalization_basicOpen (rs Z (hDO k) (f l))
    obtain ⟨⟨y, ⟨_, ⟨n, rfl⟩⟩⟩, hy⟩ := IsLocalization.surj (.powers (rs Z (hDO k) (f l)))
      (rs Z (e.le.trans (inf_le_inf (hDa k) (hDa l))) (φ (a k) (a l)))
    refine ⟨n, y, ?_⟩
    have hy' : rs Z (Z.basicOpen_le _) y = rs Z (Z.basicOpen_le _) (rs Z (hDO k) (f l)) ^ n *
        rs Z (e.le.trans (inf_le_inf (hDa k) (hDa l))) (φ (a k) (a l)) := by
      have h' : rs Z (e.le.trans (inf_le_inf (hDa k) (hDa l))) (φ (a k) (a l)) *
          rs Z (Z.basicOpen_le _) (rs Z (hDO k) (f l) ^ n) = rs Z (Z.basicOpen_le _) y := hy
      rw [map_pow, mul_comm] at h'
      exact h'.symm
    simpa only [rs_rs, map_mul, map_pow] using congrArg (rs Z e.ge) hy'
  choose n u hu using h2
  obtain ⟨A, hA⟩ := (Set.finite_range fun p : s × s ↦ n p.1 p.2).bddAbove
  have hA' : ∀ k l, n k l ≤ A := fun k l ↦ hA ⟨(k, l), rfl⟩
  let u' : ∀ k l : s, Γ(Z, D k) := fun k l ↦ rs Z (hDO k) (f l) ^ (A - n k l) * u k l
  have hu' : ∀ k l (M : Z.Opens) (hk : M ≤ D k) (hl : M ≤ D l), rs Z hk (u' k l) =
      rs Z (hk.trans (hDO k)) (f l) ^ A * rs Z (le_inf (hk.trans (hDa k)) (hl.trans (hDa l)))
        (φ (a k) (a l)) := by
    intro k l M hk hl
    have := congrArg (rs Z (le_inf hk hl)) (hu k l)
    simp only [u', rs_rs, map_mul, map_pow] at this ⊢
    rw [this, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (hA' k l)]
  have h3 : ∀ k m l, ∃ n : ℕ, rs Z ((inf_le_left : D k ⊓ D m ≤ D k).trans (hDO k)) (f l) ^ n *
      (rs Z inf_le_left (u' k l) - rs Z inf_le_right (u' m l) -
        rs Z (inf_le_left.trans (hDO k)) (f l) ^ A *
          rs Z (inf_le_inf (hDa k) (hDa m)) (φ (a k) (a m))) = 0 := by
    intro k m l
    have haff : IsAffineOpen (D k ⊓ D m) := by
      rw [← hbo (D k) (hDO k) m]; exact (hDaff k).basicOpen _
    let fl' := rs Z ((inf_le_left : D k ⊓ D m ≤ D k).trans (hDO k)) (f l)
    have hloc := haff.isLocalization_basicOpen fl'
    have hzero : rs Z (Z.basicOpen_le fl')
        (rs Z inf_le_left (u' k l) - rs Z inf_le_right (u' m l) -
          rs Z (inf_le_left.trans (hDO k)) (f l) ^ A *
            rs Z (inf_le_inf (hDa k) (hDa m)) (φ (a k) (a m))) = 0 := by
      have e := hbo (D k ⊓ D m) (inf_le_left.trans (hDO k)) l
      have hk := e.le.trans (inf_le_left.trans inf_le_left)
      have hm := e.le.trans (inf_le_left.trans inf_le_right)
      have hl := e.le.trans inf_le_right
      have e1 := hu' k l _ hk hl
      have e2 := hu' m l _ hm hl
      have e3 := hφ (a k) (a m) (a l) _ (hk.trans (hDa k)) (hm.trans (hDa m)) (hl.trans (hDa l))
      simp only [rs_rs, map_mul, map_pow, map_sub]
      rw [e1, e2, ← e3]
      ring
    obtain ⟨⟨_, ⟨n, rfl⟩⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (.powers fl') _ _).mp hzero
    exact ⟨n, hn⟩
  choose n' hn' using h3
  obtain ⟨B, hB⟩ := (Set.finite_range fun p : s × s × s ↦ n' p.1 p.2.1 p.2.2).bddAbove
  have hB' : ∀ k m l, n' k m l ≤ B := fun k m l ↦ hB ⟨(k, m, l), rfl⟩
  have hspan' : Ideal.span (Set.range fun l ↦ f l ^ (B + A)) = ⊤ := by
    have := Ideal.span_pow_eq_top _ hspan (B + A)
    rwa [← Set.range_comp] at this
  obtain ⟨e, he⟩ := (Ideal.mem_span_range_iff_exists_fun).mp
    ((Ideal.eq_top_iff_one _).mp hspan')
  let g : ∀ k, Γ(Z, D k) := fun k ↦ -∑ l, rs Z (hDO k) (e l * f l ^ B) * u' k l
  let ψ : ∀ k b, Γ(Z, D k ⊓ V b) := fun k b ↦
    rs Z (le_inf inf_le_right (inf_le_left.trans (hDa k))) (φ b (a k))
  refine splits_glue D ψ ?_ g ?_ O hcov
  · intro k b d N hk hb hd
    have := hφ b d (a k) N hb hd (hk.trans (hDa k))
    simp only [ψ, rs_rs]
    linear_combination this
  · intro k m b M hk hm hb
    have e1 := hφ b (a k) (a m) M hb (hk.trans (hDa k)) (hm.trans (hDa m))
    have hM := hk.trans (hDO k)
    have e2 : ∀ l, rs Z hM (e l * f l ^ B) * rs Z hk (u' k l) -
          rs Z hM (e l * f l ^ B) * rs Z hm (u' m l) =
        rs Z hM (e l * f l ^ (B + A)) *
          rs Z (le_inf (hk.trans (hDa k)) (hm.trans (hDa m))) (φ (a k) (a m)) := by
      intro l
      have := congrArg (rs Z (le_inf hk hm)) (hn' k m l)
      obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le (hB' k m l)
      simp only [rs_rs, map_mul, map_pow, map_sub, map_zero] at this ⊢
      rw [hc]
      linear_combination (rs Z hM (e l) * rs Z hM (f l) ^ c) * this
    have e3 := Finset.sum_congr (rfl : (Finset.univ : Finset s) = _) (fun l _ ↦ e2 l)
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← map_sum, he, map_one, one_mul] at e3
    simp only [ψ, g, rs_rs, map_neg, map_sum, map_mul] at e3 ⊢
    linear_combination e3 + e1

end CechHelpers

section TensorAndPushout

private lemma mem_range_rTensor_of_forall_dual {R C₀ C₁ B : Type} [CommRing R] (hR : IsField R)
    [AddCommGroup C₀] [Module R C₀] [AddCommGroup C₁] [Module R C₁] [AddCommGroup B] [Module R B]
    (δ : C₀ →ₗ[R] C₁) (z : C₁ ⊗[R] B)
    (h : ∀ l : C₁ →ₗ[R] R, l ∘ₗ δ = 0 → TensorProduct.lid R B (l.rTensor B z) = 0) :
    ∃ y, δ.rTensor B y = z := by
  classical
  let := hR.toField
  have hex := rTensor_exact B (LinearMap.exact_map_mkQ_range δ) (Submodule.mkQ_surjective _)
  refine (hex z).mp ?_
  let b := Module.Basis.ofVectorSpace R (C₁ ⧸ LinearMap.range δ)
  apply (TensorProduct.equivFinsuppOfBasisLeft b).injective
  ext i
  have h1 := h (b.coord i ∘ₗ (LinearMap.range δ).mkQ) (by
    ext x
    simp [(Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self δ x)])
  rw [map_zero, Finsupp.zero_apply, ← h1]
  clear h h1
  induction z with
  | tmul x y => simp
  | add x y hx hy => simp only [map_add (f := _), Finsupp.add_apply, hx, hy]

variable {S X Y Z T : Scheme.{0}}

private def Fn (_ : X ⟶ S) (U : X.Opens) : Type := Γ(X, U)

private instance (i : X ⟶ S) (U : X.Opens) : CommRing (Fn i U) :=
  inferInstanceAs (CommRing Γ(X, U))

private instance (i : X ⟶ S) (U : X.Opens) : Algebra Γ(S, ⊤) (Fn i U) :=
  (show Γ(S, ⊤) →+* Fn i U from (i.appLE ⊤ U le_top).hom).toAlgebra

private lemma appLE_appLE (f : T ⟶ X) (g : X ⟶ Y) (h : T ⟶ Y) (e : f ≫ g = h) {W : Y.Opens}
    {U : X.Opens} {N : T.Opens} (h1 : U ≤ g ⁻¹ᵁ W) (h2 : N ≤ f ⁻¹ᵁ U) (h3 : N ≤ h ⁻¹ᵁ W)
    (x : Γ(Y, W)) :
    (f.appLE U N h2).hom ((g.appLE W U h1).hom x) = (h.appLE W N h3).hom x := by
  subst e
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]

private lemma id_appLE {U N : X.Opens} (h : N ≤ (𝟙 X : X ⟶ X) ⁻¹ᵁ U) (x : Γ(X, U)) :
    ((𝟙 X : X ⟶ X).appLE U N h).hom x = rs X (show N ≤ U from h) x := by
  simp only [Scheme.Hom.appLE, rs]
  rfl

private def pb {iT : T ⟶ S} {iX : X ⟶ S} (g : T ⟶ X) (hg : g ≫ iX = iT) (U : X.Opens)
    (N : T.Opens) (e : N ≤ g ⁻¹ᵁ U) : Fn iX U →ₐ[Γ(S, ⊤)] Fn iT N where
  toRingHom := (g.appLE U N e).hom
  commutes' r := appLE_appLE g iX iT hg _ _ _ r

private def rsA (iX : X ⟶ S) {U V : X.Opens} (h : U ≤ V) :
    Fn iX V →ₐ[Γ(S, ⊤)] Fn iX U where
  toRingHom := rs X h
  commutes' r := rs_appLE iX h _ r

private def evA {iY : Y ⟶ S} (y : S ⟶ Y) (hy : y ≫ iY = 𝟙 S) (W : Y.Opens)
    (e : ⊤ ≤ y ⁻¹ᵁ W) : Fn iY W →ₐ[Γ(S, ⊤)] Γ(S, ⊤) where
  toRingHom := (y.appLE W ⊤ e).hom
  commutes' r := ((appLE_appLE y iY _ hy _ _ le_top r).trans (id_appLE _ _)).trans (rs_self _ _)

variable {p : Z ⟶ X} {q : Z ⟶ Y} {iX : X ⟶ S} {iY : Y ⟶ S} (H : IsPullback p q iX iY)

private def mm (U : X.Opens) (W : Y.Opens) (O : Z.Opens) (hU : O ≤ p ⁻¹ᵁ U)
    (hW : O ≤ q ⁻¹ᵁ W) : Fn iX U ⊗[Γ(S, ⊤)] Fn iY W →ₐ[Γ(S, ⊤)] Fn (p ≫ iX) O :=
  Algebra.TensorProduct.productMap (pb p rfl U O hU) (pb q H.w.symm W O hW)

private lemma mm_bijective [IsAffine S] {U : X.Opens} {W : Y.Opens} (hU : IsAffineOpen U)
    (hW : IsAffineOpen W) :
    Function.Bijective (mm H U W (p ⁻¹ᵁ U ⊓ q ⁻¹ᵁ W) inf_le_left inf_le_right) := by
  have po := (isIso_pushoutSection_iff H (US := ⊤) (UT := W) (UX := U) le_top le_top rfl).1
    (isIso_pushoutSection_of_isAffineOpen H _ _ _ (isAffineOpen_top _) hW hU)
  have h1 := CommRingCat.isPushout_tensorProduct Γ(S, ⊤) (Fn iX U) (Fn iY W)
  let e := h1.isoIsPushout _ _ po
  have : e.hom = CommRingCat.ofHom
      (mm H U W (p ⁻¹ᵁ U ⊓ q ⁻¹ᵁ W) inf_le_left inf_le_right).toRingHom := by
    refine h1.hom_ext ?_ ?_
    · refine (h1.inl_isoIsPushout_hom _ _ po).trans ?_
      ext x
      exact (Algebra.TensorProduct.productMap_left_apply (pb p rfl U _ inf_le_left)
        (pb q H.w.symm W _ inf_le_right) x).symm
    · refine (h1.inr_isoIsPushout_hom _ _ po).trans ?_
      ext x
      exact (Algebra.TensorProduct.productMap_right_apply (pb p rfl U _ inf_le_left)
        (pb q H.w.symm W _ inf_le_right) x).symm
  have hb := ConcreteCategory.bijective_of_isIso e.hom
  rwa [this] at hb

variable {ι : Type}

private def MM (U : ι → X.Opens) (W : Y.Opens) (i : ι) (O : Z.Opens) (hU : O ≤ p ⁻¹ᵁ U i)
    (hW : O ≤ q ⁻¹ᵁ W) : (∀ i, Fn iX (U i)) ⊗[Γ(S, ⊤)] Fn iY W →+ Γ(Z, O) :=
  ((mm H (U i) W O hU hW).toLinearMap ∘ₗ (LinearMap.proj i).rTensor _).toAddMonoidHom

private lemma MM_tmul (U : ι → X.Opens) (W : Y.Opens) (i : ι) (O : Z.Opens) (hU : O ≤ p ⁻¹ᵁ U i)
    (hW : O ≤ q ⁻¹ᵁ W) (a : ∀ i, Fn iX (U i)) (b : Fn iY W) :
    MM H U W i O hU hW (a ⊗ₜ b) = (p.appLE (U i) O hU).hom (a i) * (q.appLE W O hW).hom b := rfl

private lemma MM_eq [Fintype ι] [DecidableEq ι] (U : ι → X.Opens) (W : Y.Opens) (i : ι)
    (O : Z.Opens) (hU : O ≤ p ⁻¹ᵁ U i) (hW : O ≤ q ⁻¹ᵁ W) (z) :
    MM H U W i O hU hW z = mm H (U i) W O hU hW (TensorProduct.piLeft _ _ _ z i) := by
  induction z with
  | tmul x y => rw [MM_tmul]; simp [mm]; rfl
  | add x y hx hy => simp only [map_add (f := _), Pi.add_apply, hx, hy]; rfl

private lemma MM_surj [IsAffine S] [Finite ι] {U : ι → X.Opens} {W : Y.Opens}
    (hU : ∀ i, IsAffineOpen (U i)) (hW : IsAffineOpen W)
    (c : ∀ i, Γ(Z, p ⁻¹ᵁ U i ⊓ q ⁻¹ᵁ W)) :
    ∃ z, ∀ i, MM H U W i _ inf_le_left inf_le_right z = c i := by
  classical
  have := Fintype.ofFinite ι
  choose w hw using fun i ↦ (mm_bijective H (hU i) hW).2 (c i)
  refine ⟨(TensorProduct.piLeft _ _ _).symm w, fun i ↦ ?_⟩
  rw [MM_eq, LinearEquiv.apply_symm_apply, hw]

private lemma MM_inj [IsAffine S] [Finite ι] {U : ι → X.Opens} {W : Y.Opens}
    (hU : ∀ i, IsAffineOpen (U i)) (hW : IsAffineOpen W) (z)
    (h : ∀ i, MM H U W i _ inf_le_left inf_le_right z = 0) : z = 0 := by
  classical
  have := Fintype.ofFinite ι
  apply (TensorProduct.piLeft _ _ _).injective
  funext i
  apply (mm_bijective H (hU i) hW).1
  rw [← MM_eq, h, map_zero, Pi.zero_apply, map_zero]
  rfl

private lemma rs_MM (U : ι → X.Opens) (W : Y.Opens) (i : ι) {O O' : Z.Opens} (h : O' ≤ O)
    (hU : O ≤ p ⁻¹ᵁ U i) (hW : O ≤ q ⁻¹ᵁ W) (z) :
    rs Z h (MM H U W i O hU hW z) = MM H U W i O' (h.trans hU) (h.trans hW) z := by
  induction z with
  | tmul x y =>
    rw [MM_tmul, MM_tmul, map_mul]
    exact congrArg₂ _ (rs_appLE p h hU _) (rs_appLE q h hW _)
  | add x y hx hy => simp only [map_add (f := _), hx, hy]

private lemma MM_lTensor (U : ι → X.Opens) {W W' : Y.Opens} (h : W' ≤ W) (i : ι) (O : Z.Opens)
    (hU : O ≤ p ⁻¹ᵁ U i) (hW : O ≤ q ⁻¹ᵁ W') (z) :
    MM H U W' i O hU hW ((rsA iY h).toLinearMap.lTensor _ z) =
      MM H U W i O hU (hW.trans (q.preimage_mono h)) z := by
  induction z with
  | tmul x y =>
    rw [LinearMap.lTensor_tmul, MM_tmul, MM_tmul]
    exact congrArg _ (appLE_rs q h hW y)
  | add x y hx hy => simp only [map_add (f := _), hx, hy]

private def dlt (iX : X ⟶ S) (U : ι → X.Opens) :
    (∀ i, Fn iX (U i)) →ₗ[Γ(S, ⊤)] ∀ k : ι × ι, Fn iX (U k.1 ⊓ U k.2) :=
  LinearMap.pi fun k ↦ (rsA iX inf_le_left).toLinearMap ∘ₗ LinearMap.proj k.1 -
    (rsA iX inf_le_right).toLinearMap ∘ₗ LinearMap.proj k.2

private lemma dlt_apply (iX : X ⟶ S) (U : ι → X.Opens) (x : ∀ i, Fn iX (U i)) (k : ι × ι) :
    dlt iX U x k = (rs X inf_le_left (x k.1) - rs X inf_le_right (x k.2) : Γ(X, U k.1 ⊓ U k.2)) :=
  rfl

private lemma MM_dlt (U : ι → X.Opens) (W : Y.Opens) (k : ι × ι) (O : Z.Opens)
    (hU : O ≤ p ⁻¹ᵁ (U k.1 ⊓ U k.2)) (hW : O ≤ q ⁻¹ᵁ W) (z) :
    MM H (fun k : ι × ι ↦ U k.1 ⊓ U k.2) W k O hU hW ((dlt iX U).rTensor _ z) =
      MM H U W k.1 O (hU.trans (p.preimage_mono inf_le_left)) hW z -
        MM H U W k.2 O (hU.trans (p.preimage_mono inf_le_right)) hW z := by
  induction z with
  | tmul x y =>
    rw [LinearMap.rTensor_tmul, MM_tmul, MM_tmul, MM_tmul, dlt_apply, map_sub, sub_mul]
    exact congrArg₂ _ (congrArg (· * _) (appLE_rs p _ hU _)) (congrArg (· * _) (appLE_rs p _ hU _))
  | add x y hx hy => simp only [map_add (f := _), hx, hy]; ring

private lemma section_MM {y : S ⟶ Y} (hy : y ≫ iY = 𝟙 S) {s : X ⟶ Z} (hs : s ≫ p = 𝟙 X)
    (hs' : s ≫ q = iX ≫ y) (U : ι → X.Opens) (W : Y.Opens) (e : ⊤ ≤ y ⁻¹ᵁ W) (i : ι)
    (O : Z.Opens) (hU : O ≤ p ⁻¹ᵁ U i) (hW : O ≤ q ⁻¹ᵁ W) (hO : U i ≤ s ⁻¹ᵁ O) (z) :
    (s.appLE O (U i) hO).hom (MM H U W i O hU hW z) =
      TensorProduct.rid _ _ ((evA y hy W e).toLinearMap.lTensor _ z) i := by
  induction z with
  | tmul a b =>
    have h3 : U i ≤ (iX ≫ y) ⁻¹ᵁ W := le_top.trans (iX.preimage_mono e)
    rw [LinearMap.lTensor_tmul, MM_tmul, map_mul, TensorProduct.rid_tmul, Pi.smul_apply,
      Algebra.smul_def, mul_comm]
    exact congrArg₂ _ ((appLE_appLE s q _ hs' hW hO h3 b).trans
      (appLE_appLE iX y _ rfl e le_top h3 b).symm)
      (((appLE_appLE s p _ hs hU hO le_rfl (a i)).trans (id_appLE _ _)).trans (rs_self _ _))
  | add x y hx hy => simp only [map_add (f := _), hx, hy]; rfl

private lemma lid_rTensor_lTensor {R C A B : Type} [CommRing R] [AddCommGroup C] [Module R C]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] (l : C →ₗ[R] R) (f : B →ₗ[R] A)
    (w : C ⊗[R] B) : TensorProduct.lid R A (l.rTensor A (f.lTensor C w)) =
      f (TensorProduct.lid R B (l.rTensor B w)) := by
  induction w with
  | tmul a b => simp
  | add a b ha hb => simp only [map_add (f := _), ha, hb]

private lemma apply_lid_rTensor {R C B : Type} [CommRing R] [AddCommGroup C] [Module R C]
    [AddCommGroup B] [Module R B] (l : C →ₗ[R] R) (f : B →ₗ[R] R) (w : C ⊗[R] B) :
    f (TensorProduct.lid R B (l.rTensor B w)) = l (TensorProduct.rid R C (f.lTensor C w)) := by
  induction w with
  | tmul a b => simp [mul_comm]
  | add a b ha hb => simp only [map_add (f := _), ha, hb]

private lemma isAffineOpen_prod (H : IsPullback p q iX iY) [IsAffine S] {U : X.Opens} {W : Y.Opens}
    (hU : IsAffineOpen U) (hW : IsAffineOpen W) : IsAffineOpen (p ⁻¹ᵁ U ⊓ q ⁻¹ᵁ W) := by
  have : IsAffine _ := isAffineOpen_top S
  have : IsAffine _ := hU
  have : IsAffine _ := hW
  exact .of_isIso (Scheme.Hom.isPullback_resLE H (US := ⊤) (UT := W) (UX := U) le_top le_top
    rfl).isoPullback.hom

private lemma exists_splits_preimage (H : IsPullback p q iX iY)
    {I : Type} {V : I → Z.Opens} {φ : ∀ a b, Γ(Z, V a ⊓ V b)}
    [IsAffine S] (hR : IsField Γ(S, ⊤)) [CompactSpace X]
    (hX : ∀ U U' : X.Opens, IsAffineOpen U → IsAffineOpen U' → IsAffineOpen (U ⊓ U'))
    (hY : ∀ U U' : Y.Opens, IsAffineOpen U → IsAffineOpen U' → IsAffineOpen (U ⊓ U'))
    (hiY : Function.Surjective iY.appTop.hom)
    {y : S ⟶ Y} (hy : y ≫ iY = 𝟙 S) {s : X ⟶ Z} (hs : s ≫ p = 𝟙 X) (hs' : s ≫ q = iX ≫ y)
    (W₀ : Y.affineOpens) (hW₀ : ⊤ ≤ y ⁻¹ᵁ W₀.1)
    (hV : ⨆ a, V a = ⊤) (hφ : IsCocycle V φ) (ρ : ∀ a, Γ(X, s ⁻¹ᵁ V a))
    (hρ : ∀ a b, (s.app (V a ⊓ V b)).hom (φ a b) =
      rs X (s.preimage_mono inf_le_left) (ρ a) - rs X (s.preimage_mono inf_le_right) (ρ b))
    (W : Y.affineOpens) : ∃ τ, Splits V φ (q ⁻¹ᵁ W.1) τ := by
  obtain ⟨I₀, hI₀, e⟩ := isCompact_iff_finite_and_eq_biUnion_affineOpens.mp
    (show IsCompact ((⊤ : X.Opens) : Set X) by simpa using isCompact_univ)
  have := hI₀.to_subtype
  let U : I₀ → X.Opens := fun i ↦ i.1.1
  have hU : ∀ i, IsAffineOpen (U i) := fun i ↦ i.1.2
  have hUtop : iSup U = ⊤ := by rw [e, iSup_subtype]
  let U₂ : I₀ × I₀ → X.Opens := fun k ↦ U k.1 ⊓ U k.2
  have hU₂ : ∀ k, IsAffineOpen (U₂ k) := fun k ↦ hX _ _ (hU _) (hU _)
  have l1 : ∀ k : I₀ × I₀, p ⁻¹ᵁ U₂ k ≤ p ⁻¹ᵁ U k.1 := fun k ↦ p.preimage_mono inf_le_left
  have l2 : ∀ k : I₀ × I₀, p ⁻¹ᵁ U₂ k ≤ p ⁻¹ᵁ U k.2 := fun k ↦ p.preimage_mono inf_le_right
  choose σ hσ using fun (i : I₀) (j : Y.affineOpens) ↦
    exists_splits_of_isAffineOpen hV hφ (isAffineOpen_prod H (hU i) j.2)
  choose c hc using fun (j : Y.affineOpens) (k : I₀ × I₀) ↦
    exists_isDiff hV (hσ k.1 j) (hσ k.2 j) (P := p ⁻¹ᵁ U₂ k ⊓ q ⁻¹ᵁ j.1)
      (inf_le_inf_right _ (l1 k)) (inf_le_inf_right _ (l2 k))
  choose z hz using fun j : Y.affineOpens ↦ MM_surj H hU₂ j.2 (c j)
  have hcompat : ∀ (j k : Y.affineOpens), ∃ w,
      (rsA iY (inf_le_left : j.1 ⊓ k.1 ≤ j.1)).toLinearMap.lTensor _ (z j) -
        (rsA iY inf_le_right).toLinearMap.lTensor _ (z k) - (dlt iX U).rTensor _ w = 0 := by
    intro j k
    have hW' := hY _ _ j.2 k.2
    have m1 : q ⁻¹ᵁ (j.1 ⊓ k.1) ≤ q ⁻¹ᵁ j.1 := q.preimage_mono inf_le_left
    have m2 : q ⁻¹ᵁ (j.1 ⊓ k.1) ≤ q ⁻¹ᵁ k.1 := q.preimage_mono inf_le_right
    choose d hd using fun i : I₀ ↦ exists_isDiff hV (hσ i j) (hσ i k)
      (P := p ⁻¹ᵁ U i ⊓ q ⁻¹ᵁ (j.1 ⊓ k.1)) (inf_le_inf_left _ m1) (inf_le_inf_left _ m2)
    obtain ⟨w, hw⟩ := MM_surj H hU hW' d
    refine ⟨w, MM_inj H hU₂ hW' _ fun m ↦ ?_⟩
    rw [map_sub, map_sub, MM_lTensor, MM_lTensor, MM_dlt]
    have a1 := congrArg (rs Z (inf_le_inf_left (p ⁻¹ᵁ U₂ m) m1)) (hz j m)
    have a2 := congrArg (rs Z (inf_le_inf_left (p ⁻¹ᵁ U₂ m) m2)) (hz k m)
    have a3 := congrArg (rs Z (inf_le_inf_right (q ⁻¹ᵁ (j.1 ⊓ k.1)) (l1 m))) (hw m.1)
    have a4 := congrArg (rs Z (inf_le_inf_right (q ⁻¹ᵁ (j.1 ⊓ k.1)) (l2 m))) (hw m.2)
    rw [rs_MM] at a1 a2 a3 a4
    rw [a1, a2, a3, a4]
    refine loc V (by rw [hV]; exact le_top) _ _ fun a ↦ ?_
    have b1 := hc j m a (p ⁻¹ᵁ U₂ m ⊓ q ⁻¹ᵁ (j.1 ⊓ k.1) ⊓ V a)
      (inf_le_left.trans (inf_le_inf_left _ m1)) inf_le_right
    have b2 := hc k m a (p ⁻¹ᵁ U₂ m ⊓ q ⁻¹ᵁ (j.1 ⊓ k.1) ⊓ V a)
      (inf_le_left.trans (inf_le_inf_left _ m2)) inf_le_right
    have b3 := hd m.1 a (p ⁻¹ᵁ U₂ m ⊓ q ⁻¹ᵁ (j.1 ⊓ k.1) ⊓ V a)
      (inf_le_left.trans (inf_le_inf_right _ (l1 m))) inf_le_right
    have b4 := hd m.2 a (p ⁻¹ᵁ U₂ m ⊓ q ⁻¹ᵁ (j.1 ⊓ k.1) ⊓ V a)
      (inf_le_left.trans (inf_le_inf_right _ (l2 m))) inf_le_right
    simp only [map_sub, map_zero, rs_rs]
    linear_combination b1 - b2 - b3 + b4
  have hN : ∀ (N : X.Opens), N ≤ s ⁻¹ᵁ (p ⁻¹ᵁ N ⊓ q ⁻¹ᵁ W₀.1) := by
    intro N
    rw [s.preimage_inf, ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, hs, hs']
    exact le_inf le_rfl (le_top.trans (iX.preimage_mono hW₀))
  obtain ⟨x, hx⟩ := pull_coboundary hV s ρ hρ (fun i ↦ p ⁻¹ᵁ U i ⊓ q ⁻¹ᵁ W₀.1)
    (fun i ↦ σ i W₀) (fun i ↦ hσ i W₀) U (fun i ↦ hN _)
  have hz₀ : TensorProduct.rid _ _ ((evA y hy W₀.1 hW₀).toLinearMap.lTensor _ (z W₀)) =
      dlt iX U x := by
    funext m
    refine (section_MM H hy hs hs' U₂ W₀.1 hW₀ m _ inf_le_left inf_le_right (hN _) (z W₀)).symm.trans ?_
    rw [hz W₀ m]
    exact hx m.1 m.2 _ _ _ _ (hc W₀ m) _ inf_le_left inf_le_right _
  have hl : ∀ l : (∀ k, Fn iX (U₂ k)) →ₗ[Γ(S, ⊤)] Γ(S, ⊤), l ∘ₗ dlt iX U = 0 →
      TensorProduct.lid _ _ (l.rTensor _ (z W)) = 0 := by
    intro l hl
    let b : ∀ j : Y.affineOpens, Fn iY j.1 := fun j ↦ TensorProduct.lid _ _ (l.rTensor _ (z j))
    obtain ⟨β, hβ⟩ := glue ⊤ (fun j : Y.affineOpens ↦ j.1) (fun _ ↦ le_top)
      (iSup_affineOpens_eq_top Y).ge b (by
        intro j k
        obtain ⟨w, hw⟩ := hcompat j k
        have := congrArg (fun t ↦ TensorProduct.lid _ _ (l.rTensor _ t)) hw
        simp only [map_sub, map_zero] at this
        rw [lid_rTensor_lTensor, lid_rTensor_lTensor, ← LinearMap.rTensor_comp_apply, hl] at this
        simp only [LinearMap.rTensor_zero, LinearMap.zero_apply, map_zero, sub_zero] at this
        exact sub_eq_zero.mp this)
    obtain ⟨r, rfl⟩ := hiY β
    have hb : ∀ j : Y.affineOpens, b j = algebraMap Γ(S, ⊤) (Fn iY j.1) r := by
      intro j
      refine (hβ j).symm.trans ?_
      have : iY.appTop = iY.appLE ⊤ ⊤ le_top := iY.app_eq_appLE (U := ⊤)
      rw [this]
      exact rs_appLE iY _ _ r
    have hr : r = 0 := by
      have h1 := apply_lid_rTensor l (evA y hy W₀.1 hW₀).toLinearMap (z W₀)
      rw [hz₀, show l (dlt iX U x) = 0 from LinearMap.congr_fun hl x] at h1
      have h2 : evA y hy W₀.1 hW₀ (b W₀) = 0 := h1
      rwa [hb, AlgHom.commutes] at h2
    have := hb W
    rwa [hr, map_zero] at this
  obtain ⟨w, hw⟩ := mem_range_rTensor_of_forall_dual hR (dlt iX U) (z W) hl
  refine splits_glue (fun i ↦ p ⁻¹ᵁ U i ⊓ q ⁻¹ᵁ W.1) (fun i ↦ σ i W) (fun i ↦ hσ i W)
    (fun i ↦ MM H U W.1 i _ inf_le_left inf_le_right w) ?_ _ ?_
  · intro i k a M hi hk ha
    have hM : M ≤ p ⁻¹ᵁ U₂ (i, k) ⊓ q ⁻¹ᵁ W.1 := by
      refine le_inf ?_ (hi.trans inf_le_right)
      rw [p.preimage_inf]
      exact le_inf (hi.trans inf_le_left) (hk.trans inf_le_left)
    have b1 := hc W (i, k) a M hM ha
    rw [← hz W (i, k), rs_MM, ← hw, MM_dlt] at b1
    rw [rs_MM, rs_MM]
    exact b1.symm
  · rw [← iSup_inf_eq, ← p.preimage_iSup, hUtop]
    exact le_inf le_top le_rfl

private lemma exists_splits_top (H : IsPullback p q iX iY)
    {I : Type} {V : I → Z.Opens} {φ : ∀ a b, Γ(Z, V a ⊓ V b)}
    [IsAffine S] [Flat iY] [CompactSpace X] [QuasiSeparatedSpace X]
    (hY : ∀ U U' : Y.Opens, IsAffineOpen U → IsAffineOpen U' → IsAffineOpen (U ⊓ U'))
    (hiX : Function.Bijective iX.appTop.hom) {t : Y ⟶ Z} (ht : t ≫ q = 𝟙 Y)
    (hV : ⨆ a, V a = ⊤) (ρ : ∀ a, Γ(Y, t ⁻¹ᵁ V a))
    (hρ : ∀ a b, (t.app (V a ⊓ V b)).hom (φ a b) =
      rs Y (t.preimage_mono inf_le_left) (ρ a) - rs Y (t.preimage_mono inf_le_right) (ρ b))
    (hτ : ∀ W : Y.affineOpens, ∃ τ, Splits V φ (q ⁻¹ᵁ W.1) τ) : ∃ χ, Splits V φ ⊤ χ := by
  choose τ hτ using hτ
  have hN : ∀ N : Y.Opens, N ≤ t ⁻¹ᵁ (q ⁻¹ᵁ N) := by
    intro N
    rw [← Scheme.Hom.comp_preimage, ht]
    exact le_rfl
  have hN' : ∀ N : Y.Opens, N ≤ (𝟙 Y : Y ⟶ Y) ⁻¹ᵁ N := fun _ ↦ le_rfl
  obtain ⟨x, hx⟩ := pull_coboundary hV t ρ hρ (fun j : Y.affineOpens ↦ q ⁻¹ᵁ j.1) τ hτ
    (fun j ↦ j.1) (fun j ↦ hN _)
  refine splits_glue (fun j : Y.affineOpens ↦ q ⁻¹ᵁ j.1) τ hτ
    (fun j ↦ (q.appLE j.1 _ le_rfl).hom (x j)) ?_ ⊤ ?_
  · intro j k a M hj hk ha
    have hW' := hY _ _ j.2 k.2
    have m1 : q ⁻¹ᵁ (j.1 ⊓ k.1) ≤ q ⁻¹ᵁ j.1 := q.preimage_mono inf_le_left
    have m2 : q ⁻¹ᵁ (j.1 ⊓ k.1) ≤ q ⁻¹ᵁ k.1 := q.preimage_mono inf_le_right
    obtain ⟨e, he⟩ := exists_isDiff hV (hτ j) (hτ k) m1 m2
    have po := (isIso_pushoutSection_iff H (US := ⊤) (UT := j.1 ⊓ k.1) (UX := ⊤)
      (UY := q ⁻¹ᵁ (j.1 ⊓ k.1)) le_top le_top (by simp)).1
      (isIso_pushoutSection_of_isQuasiSeparated_of_flat_right H _ _ _ (isAffineOpen_top _) hW'
        (by simpa using isCompact_univ) (by simpa using isQuasiSeparated_univ))
    have : IsIso (iX.appLE ⊤ ⊤ le_top) := by
      have e : iX.appTop = iX.appLE ⊤ ⊤ le_top := iX.app_eq_appLE (U := ⊤)
      rw [← e]
      exact (ConcreteCategory.isIso_iff_bijective _).mpr hiX
    have hiso := po.isIso_inr_of_isIso
    obtain ⟨u, hu⟩ := (ConcreteCategory.bijective_of_isIso
      (q.appLE (j.1 ⊓ k.1) (q ⁻¹ᵁ (j.1 ⊓ k.1)) le_rfl)).2 e
    have hu' : (q.appLE (j.1 ⊓ k.1) (q ⁻¹ᵁ (j.1 ⊓ k.1)) le_rfl).hom u = e := hu
    have h1 := hx j k _ m1 m2 e he (j.1 ⊓ k.1) inf_le_left inf_le_right (hN _)
    rw [← hu', appLE_appLE t q _ ht _ _ (hN' _), id_appLE, rs_self] at h1
    have hM : M ≤ q ⁻¹ᵁ (j.1 ⊓ k.1) := by rw [q.preimage_inf]; exact le_inf hj hk
    have h2 := he a M hM ha
    rw [← hu', h1] at h2
    simp only [map_sub, appLE_rs, rs_appLE] at h2 ⊢
    exact h2.symm
  · rw [← q.preimage_iSup, iSup_affineOpens_eq_top]
    exact le_top

private lemma isAffineOpen_inf_of_isSeparated {X S : Scheme.{0}} [IsAffine S] (f : X ⟶ S)
    [IsSeparated f] (U U' : X.Opens) (hU : IsAffineOpen U) (hU' : IsAffineOpen U') :
    IsAffineOpen (U ⊓ U') := by
  have : X.IsSeparated := ⟨by rw [← terminal.comp_from f]; infer_instance⟩
  exact hU.inf hU'

end TensorAndPushout

end KuennethOne

/-- **Čech `H¹` Künneth injectivity:** on a product `X ×_K Y` of separated quasi-compact schemes
over a field `K` with `Γ(X, ⊤) = K = Γ(Y, ⊤)` and rational points `x₀, y₀`, any Čech 1-cocycle
whose restrictions to `X × {y₀}` and `{x₀} × Y` are coboundaries is itself a coboundary. -/
theorem kuenneth_injective {K : Type} [Field K] (X Y : Over (Spec (CommRingCat.of K)))
    (x₀ : 𝟙_ _ ⟶ X) (y₀ : 𝟙_ _ ⟶ Y)
    [IsSeparated X.hom] [QuasiCompact X.hom] [IsSeparated Y.hom] [QuasiCompact Y.hom]
    (bX : Function.Bijective X.hom.appTop.hom) (bY : Function.Bijective Y.hom.appTop.hom)
    {I : Type} (V : I → (X ⊗ Y).left.Opens) (hV : ⨆ a, V a = ⊤)
    (φ : ∀ a b, Γ((X ⊗ Y).left, V a ⊓ V b))
    (hφ : ∀ a b d,
      rs (X ⊗ Y).left (inf_le_left : V a ⊓ V b ⊓ V d ≤ V a ⊓ V b) (φ a b) +
        rs (X ⊗ Y).left (le_inf (inf_le_left.trans inf_le_right) inf_le_right :
          V a ⊓ V b ⊓ V d ≤ V b ⊓ V d) (φ b d) =
      rs (X ⊗ Y).left (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
        V a ⊓ V b ⊓ V d ≤ V a ⊓ V d) (φ a d))
    (hX : ∃ ψ : ∀ a, Γ(X.left, (lift (𝟙 X) (toUnit X ≫ y₀)).left ⁻¹ᵁ V a), ∀ a b,
      ((lift (𝟙 X) (toUnit X ≫ y₀)).left.app (V a ⊓ V b)).hom (φ a b) =
        rs X.left (show (lift (𝟙 X) (toUnit X ≫ y₀)).left ⁻¹ᵁ (V a ⊓ V b) ≤
          (lift (𝟙 X) (toUnit X ≫ y₀)).left ⁻¹ᵁ V a from fun _ h ↦ h.1) (ψ a) -
        rs X.left (show (lift (𝟙 X) (toUnit X ≫ y₀)).left ⁻¹ᵁ (V a ⊓ V b) ≤
          (lift (𝟙 X) (toUnit X ≫ y₀)).left ⁻¹ᵁ V b from fun _ h ↦ h.2) (ψ b))
    (hY : ∃ ψ : ∀ a, Γ(Y.left, (lift (toUnit Y ≫ x₀) (𝟙 Y)).left ⁻¹ᵁ V a), ∀ a b,
      ((lift (toUnit Y ≫ x₀) (𝟙 Y)).left.app (V a ⊓ V b)).hom (φ a b) =
        rs Y.left (show (lift (toUnit Y ≫ x₀) (𝟙 Y)).left ⁻¹ᵁ (V a ⊓ V b) ≤
          (lift (toUnit Y ≫ x₀) (𝟙 Y)).left ⁻¹ᵁ V a from fun _ h ↦ h.1) (ψ a) -
        rs Y.left (show (lift (toUnit Y ≫ x₀) (𝟙 Y)).left ⁻¹ᵁ (V a ⊓ V b) ≤
          (lift (toUnit Y ≫ x₀) (𝟙 Y)).left ⁻¹ᵁ V b from fun _ h ↦ h.2) (ψ b)) :
    ∃ ψ : ∀ a, Γ((X ⊗ Y).left, V a), ∀ a b,
      φ a b = rs (X ⊗ Y).left inf_le_left (ψ a) - rs (X ⊗ Y).left inf_le_right (ψ b) := by
  obtain ⟨ρX, hρX⟩ := hX
  obtain ⟨ρY, hρY⟩ := hY
  have H : IsPullback (fst X Y).left (snd X Y).left X.hom Y.hom :=
    IsPullback.of_hasPullback X.hom Y.hom
  have hR : IsField Γ(Spec (CommRingCat.of K), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.toMulEquiv.isField
      (Field.toIsField K)
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : QuasiSeparatedSpace X.left := (quasiSeparated_iff_quasiSeparatedSpace X.hom).mp inferInstance
  have : Flat Y.hom := inferInstance
  have hco : KuennethOne.IsCocycle V φ := by
    intro a b d N ha hb hd
    have := congrArg (rs (X ⊗ Y).left (le_inf (le_inf ha hb) hd)) (hφ a b d)
    rw [map_add (f := _)] at this
    exact (congrArg₂ _ (rs_rs _ _ _) (rs_rs _ _ _)).symm.trans (this.trans (rs_rs _ _ _))
  let y : Spec (CommRingCat.of K) ⟶ Y.left := y₀.left
  have hy : y ≫ Y.hom = 𝟙 _ := Over.w y₀
  have hs : (lift (𝟙 X) (toUnit X ≫ y₀)).left ≫ (fst X Y).left = 𝟙 _ := by
    rw [← Over.comp_left, lift_fst]; rfl
  have hs' : (lift (𝟙 X) (toUnit X ≫ y₀)).left ≫ (snd X Y).left = X.hom ≫ y := by
    rw [← Over.comp_left, lift_snd]; rfl
  have ht : (lift (toUnit Y ≫ x₀) (𝟙 Y)).left ≫ (snd X Y).left = 𝟙 _ := by
    rw [← Over.comp_left, lift_snd]; rfl
  obtain ⟨W₀, hW₀⟩ : ∃ W₀ : Y.left.affineOpens, ⊤ ≤ y ⁻¹ᵁ W₀.1 := by
    have : y (IsLocalRing.closedPoint K) ∈ ⨆ W : Y.left.affineOpens, W.1 := by
      rw [iSup_affineOpens_eq_top]; trivial
    obtain ⟨W, hW⟩ := TopologicalSpace.Opens.mem_iSup.mp this
    refine ⟨W, fun z _ ↦ ?_⟩
    rw [Subsingleton.elim z (IsLocalRing.closedPoint K)]
    exact hW
  obtain ⟨χ, hχ⟩ := KuennethOne.exists_splits_top H
    (KuennethOne.isAffineOpen_inf_of_isSeparated Y.hom) bX ht hV ρY hρY
    (KuennethOne.exists_splits_preimage H hR (KuennethOne.isAffineOpen_inf_of_isSeparated X.hom)
      (KuennethOne.isAffineOpen_inf_of_isSeparated Y.hom) bY.2 hy hs hs' W₀ hW₀ hV hco ρX hρX)
  refine ⟨fun a ↦ rs (X ⊗ Y).left (le_inf le_top le_rfl) (χ a), fun a b ↦ ?_⟩
  have := hχ a b (V a ⊓ V b) le_top inf_le_left inf_le_right
  rw [rs_self] at this
  exact this.trans (congrArg₂ _ (rs_rs _ _ _) (rs_rs _ _ _)).symm

end New.CubePerf
