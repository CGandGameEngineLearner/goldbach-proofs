import Mathlib

section
open LinearMap
variable {k U V Z : Type} [Field k] [AddCommGroup U] [Module k U]
  [AddCommGroup V] [Module k V] [AddCommGroup Z] [Module k Z]

private theorem cubeSection (f : U →ₗ[k] V) :
    ∃ r : range f →ₗ[k] U, ∀ x : range f, f (r x) = x.val := by
  obtain ⟨r, hr⟩ := f.rangeRestrict.exists_rightInverse_of_surjective
    (by apply LinearMap.range_eq_top.mpr; rintro ⟨y,x,rfl⟩; exact ⟨x,rfl⟩)
  exact ⟨r, fun x => congrArg Subtype.val (LinearMap.congr_fun hr x)⟩

private theorem cubeSplit [FiniteDimensional k U] [FiniteDimensional k V]
    [FiniteDimensional k Z] (f : U →ₗ[k] V) (g : V →ₗ[k] Z)
    (X : Module.End k U) (Y : Module.End k V)
    (h : Function.Exact f g) (e : Y.comp f = f.comp X)
    (r : range f →ₗ[k] U) (t : range g →ₗ[k] V)
    (hr : ∀ x : range f, f (r x) = x.val) (ht : ∀ x : range g, g (t x) = x.val) :
    trace k V Y = trace k (range f) (f.rangeRestrict.comp (X.comp r)) +
      trace k (range g) (g.rangeRestrict.comp (Y.comp t)) := by
  let P : V →ₗ[k] range f := (LinearMap.id - t.comp g.rangeRestrict).codRestrict _ (by
    intro x
    apply (h _).mp
    change g (x - t (g.rangeRestrict x)) = 0
    rw [map_sub, ht]; exact sub_self _)
  have hp (x : range f) : P x.val = x := by
    have hz : g.rangeRestrict x.val = 0 := Subtype.ext ((h _).mpr x.property)
    apply Subtype.ext
    change x.val - t (g.rangeRestrict x.val) = x.val
    rw [hz, map_zero, sub_zero]
  have de : Y = (Y.comp (range f).subtype).comp P + (Y.comp t).comp g.rangeRestrict := by
    apply LinearMap.ext; intro x
    change Y x = Y (x - t (g.rangeRestrict x)) + Y (t (g.rangeRestrict x))
    rw [map_sub, sub_add_cancel]
  have eq : P.comp (Y.comp (range f).subtype) = f.rangeRestrict.comp (X.comp r) := by
    apply LinearMap.ext; intro x
    change P (Y x.val) = f.rangeRestrict (X (r x))
    have ee : Y (f (r x)) = f (X (r x)) := LinearMap.congr_fun e _
    rw [hr] at ee
    rw [ee]; exact hp (f.rangeRestrict _)
  calc
    _ = trace k V ((Y.comp (range f).subtype).comp P + (Y.comp t).comp g.rangeRestrict) := congrArg _ de
    _ = _ := by
      rw [map_add]
      apply congrArg₂ (· + ·)
      · rw [LinearMap.trace_comp_comm', eq]
      · rw [LinearMap.trace_comp_comm']

private theorem cubeLayer [FiniteDimensional k V] {I : Type} (D : Finset I)
    (A : I → Type) [∀ i, AddCommGroup (A i)] [∀ i, Module k (A i)]
    [∀ i, FiniteDimensional k (A i)] (F : Module.End k V)
    (i : ∀ s, A s →ₗ[k] V) (r : ∀ s, V →ₗ[k] A s)
    (h : ∑ s ∈ D, (i s).comp (r s) = 1) :
    trace k V F = ∑ s ∈ D, trace k (A s) ((r s).comp (F.comp (i s))) := by
  have hf : F = ∑ s ∈ D, (F.comp (i s)).comp (r s) := by
    apply LinearMap.ext; intro x
    have hx := LinearMap.congr_fun h x
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, Module.End.one_apply] at hx ⊢
    exact (congrArg F hx).symm.trans (map_sum F _ _)
  calc
    _ = trace k V (∑ s ∈ D, (F.comp (i s)).comp (r s)) := congrArg _ hf
    _ = _ := by
      rw [map_sum]; apply Finset.sum_congr rfl; intro s _
      rw [LinearMap.trace_comp_comm']
end

theorem Conjectures.LanglandsBridges.V3TraceFilteredCubeStalkDetection : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharZero k] (n : ℕ) (σ : Equiv.Perm (Fin n)),
    let S := Finset (Fin n)
    let sign := fun s : S => (-1 : k) ^
      ((s.product s).filter (fun p => p.1 < p.2 ∧ σ p.2 < σ p.1)).card
    let Op := Σ d : ℕ, Module.End k (Fin d → k)
    let W := fun x : Op => Fin x.1 → k
    let Gr := Bool → Op
    let tr := fun x : Gr => LinearMap.trace k (W (x false)) (x false).2 -
      LinearMap.trace k (W (x true)) (x true).2
    let shift := fun (s : S) (p : Bool) => if Even s.card then p else !p
    ∀ (T : ℕ → Gr) (B : ℕ → Gr) (M : S → Gr),
    (∀ p, (T 0 p).1 = 0) →
    (∀ j, j ≤ n →
      ∃ (a : ∀ p, W (T j p) →ₗ[k] W (T (j+1) p))
        (b : ∀ p, W (T (j+1) p) →ₗ[k] W (B j p))
        (c : ∀ p : Bool, W (B j p) →ₗ[k] W (T j (!p))),
        ∀ p, Function.Exact (a p) (b p) ∧ Function.Exact (b p) (c p) ∧
          Function.Exact (c p) (a (!p)) ∧
          (T (j+1) p).2.comp (a p) = (a p).comp (T j p).2 ∧
          (B j p).2.comp (b p) = (b p).comp (T (j+1) p).2 ∧
          (T j (!p)).2.comp (c p) = (c p).comp (B j p).2) →
    (∀ j, j ≤ n → ∀ p,
      ∃ (i : ∀ s : S, W (M s (shift s p)) →ₗ[k] W (B j p))
        (r : ∀ s : S, W (B j p) →ₗ[k] W (M s (shift s p))),
        (∑ s ∈ Finset.univ.filter (fun s : S => s.card = j), (i s).comp (r s)) = 1 ∧
        (∀ s, s.card = j → (r s).comp (i s) = 1) ∧
        (∀ s t : S, s.card = j → t.card = j → s ≠ t → (r t).comp (i s) = 0) ∧
        (∀ s : S, s.card = j → ∀ x, (B j p).2 (i s x) ∈ LinearMap.range (i (s.image σ))) ∧
        (∀ s : S, s.card = j → s.image σ = s →
          (B j p).2.comp (i s) = sign s • ((i s).comp (M s (shift s p)).2))) →
    tr (T (n+1)) = ∑ s ∈ Finset.univ.filter (fun s : S => s.image σ = s),
      (-1 : k)^s.card * sign s * tr (M s) ∧
    (tr (T (n+1)) ≠ 0 → ∃ s : S, s.image σ = s ∧ tr (M s) ≠ 0)) := by
  classical
  intro k _ _ n σ S sign Op W Gr tr shift T B M h0 hex hb
  have step (j : ℕ) (hj : j ≤ n) : tr (T (j+1)) = tr (T j) + tr (B j) := by
    obtain ⟨a,b,c,h⟩ := hex j hj
    obtain ⟨ab,bc,ca,ea,eb,ec⟩ := h false
    obtain ⟨ab',bc',ca',ea',eb',ec'⟩ := h true
    obtain ⟨u,hu⟩ := cubeSection (a false)
    obtain ⟨v,hv⟩ := cubeSection (b false)
    obtain ⟨w,hw⟩ := cubeSection (c false)
    obtain ⟨u',hu'⟩ := cubeSection (a true)
    obtain ⟨v',hv'⟩ := cubeSection (b true)
    obtain ⟨w',hw'⟩ := cubeSection (c true)
    dsimp only [tr]
    rw [cubeSplit _ _ _ _ ab ea u v hu hv, cubeSplit _ _ _ _ ab' ea' u' v' hu' hv',
      cubeSplit (V := W (T j false)) (c true) (a false) (B j true).2 (T j false).2 ca' ec' w' u hw' hu,
      cubeSplit (V := W (T j true)) (c false) (a true) (B j false).2 (T j true).2 ca ec w u' hw hu',
      cubeSplit _ _ _ _ bc eb v w hv hw, cubeSplit _ _ _ _ bc' eb' v' w' hv' hw']
    have cancel (A B C D E F : k) :
        (A + B) - (D + E) = ((F + A) - (C + D)) + ((B + C) - (E + F)) := by ring
    exact cancel _ _ _ _ _ _
  let τ := fun x : Op => LinearMap.trace k (W x) x.2
  have layer (j : ℕ) (hj : j ≤ n) (p : Bool) : τ (B j p) =
      ∑ s ∈ Finset.univ.filter (fun s : S => s.card = j),
        if s.image σ = s then sign s * τ (M s (shift s p)) else 0 := by
    obtain ⟨i,r,hi,hr,ho,hm,hf⟩ := hb j hj p
    refine (cubeLayer _ (fun s => W (M s (shift s p))) (B j p).2 i r hi).trans ?_
    apply Finset.sum_congr rfl; intro s hs
    have hs' := (Finset.mem_filter.mp hs).2
    by_cases e : s.image σ = s
    · rw [if_pos e, hf s hs' e, LinearMap.comp_smul, ← LinearMap.comp_assoc, hr s hs']
      have hid : (1 : Module.End k (W (M s (shift s p)))).comp (M s (shift s p)).2 =
          (M s (shift s p)).2 := rfl
      rw [hid, map_smul]; rfl
    · rw [if_neg e]
      have hz : (r s).comp ((B j p).2.comp (i s)) = 0 := by
        apply LinearMap.ext; intro x
        obtain ⟨y,hy⟩ := hm s hs' x
        have hc : (s.image σ).card = j := (Finset.card_image_of_injective _ σ.injective).trans hs'
        simp only [LinearMap.comp_apply, ← hy]
        exact LinearMap.congr_fun (ho _ _ hc hs' e) y
      rw [hz, map_zero]
  let val := fun s : S => (-1 : k)^s.card * sign s * tr (M s)
  let weight := fun s : S => if s.image σ = s then val s else 0
  have block (j : ℕ) (hj : j ≤ n) : tr (B j) =
      ∑ s ∈ Finset.univ.filter (fun s : S => s.card = j), weight s := by
    change τ (B j false) - τ (B j true) = _
    rw [layer j hj false, layer j hj true, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro s _
    by_cases e : s.image σ = s
    · by_cases he : Even s.card
      · simp only [weight, val, e, if_true, shift, he, he.neg_one_pow, τ, tr]; ring
      · have odd := Nat.not_even_iff_odd.mp he
        simp only [weight, val, e, if_true, shift, he, if_false, odd.neg_one_pow, τ, tr,
          Bool.not_false, Bool.not_true]; ring
    · simp [weight, e]
  have z (x : Op) (hx : x.1 = 0) : τ x = 0 := by
    rcases x with ⟨d,F⟩; change d = 0 at hx; subst d
    have hf : F = 0 := by apply LinearMap.ext; intro x; funext i; exact Fin.elim0 i
    simp [τ,hf]
  have total : tr (T (n+1)) = ∑ j ∈ Finset.range (n+1), tr (B j) := by
    have base : tr (T 0) = 0 := sub_eq_zero.mpr ((z _ (h0 false)).trans (z _ (h0 true)).symm)
    have ht (m : ℕ) (hm : m ≤ n+1) : tr (T m) = ∑ j ∈ Finset.range m, tr (B j) := by
      induction m with
      | zero => simpa using base
      | succ m ih => rw [step m (by omega), ih (by omega), Finset.sum_range_succ]
    exact ht _ le_rfl
  have result : tr (T (n+1)) = ∑ s ∈ Finset.univ.filter (fun s : S => s.image σ = s), val s := by
    rw [total, Finset.sum_filter]
    calc
      _ = ∑ j ∈ Finset.range (n+1), ∑ s : S, if s.card = j then weight s else 0 := by
        apply Finset.sum_congr rfl; intro j hj
        rw [block j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)), Finset.sum_filter]
      _ = _ := by
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro s _
        have hcard : s.card ≤ n := by simpa using Finset.card_le_univ s
        simp [Finset.mem_range, Nat.lt_succ_of_le hcard, weight]
  refine ⟨result, fun hn => ?_⟩
  by_contra! h
  apply hn; rw [result]; apply Finset.sum_eq_zero; intro s hs
  simp [val, h s (Finset.mem_filter.mp hs).2]
