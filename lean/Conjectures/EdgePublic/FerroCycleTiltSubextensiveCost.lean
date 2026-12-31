import Mathlib

namespace U05FerroPath
open Function Equiv Fintype Filter Topology

variable {X C J I B A : Type}

theorem period [Fintype X] [DecidableEq X] (σ : Perm X) (x : X) :
    ((List.range (card X+1)).filter (fun j => decide (0 < j ∧ (σ^j) x = x))).headD 0 =
      minimalPeriod σ x := by
  let s := (List.range (card X+1)).filter (fun j => decide (0 < j ∧ (σ^j) x = x))
  have hs : minimalPeriod σ x ∈ s :=
    List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le minimalPeriod_le_card),
      decide_eq_true ⟨minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts _), by
        rw [Perm.coe_pow,iterate_minimalPeriod]⟩⟩
  have hp : s.Pairwise (· ≤ ·) := (List.pairwise_lt_range.sublist
    (show s.Sublist (List.range (card X+1)) from List.filter_sublist)).imp fun h => h.le
  have step : ∀ j ∈ s, minimalPeriod σ x ≤ j := by
    intro j hj
    obtain ⟨h₁,h₂⟩ := of_decide_eq_true (List.mem_filter.mp hj).2
    rw [Perm.coe_pow] at h₂
    exact IsPeriodicPt.minimalPeriod_le h₁ h₂
  change s.headD 0 = _
  have he : s.headD 0 = s.head (List.ne_nil_of_mem hs) := by
    simp [List.head?_eq_some_head (List.ne_nil_of_mem hs)]
  rw [he]
  exact le_antisymm (hp.rel_head hs) (step _ (List.head_mem _))

noncomputable def orb (σ : Perm X) (x : X) : Set.range (periodicOrbit σ) :=
  ⟨_,x,rfl⟩

theorem orbEq [Fintype X] (σ : Perm X) (x y : X) :
    orb σ x = orb σ y ↔ ∃ n, (σ : X → X)^[n] x = y := by
  have hp := σ.injective.mem_periodicPts x
  constructor
  · intro e
    rw [← mem_periodicOrbit_iff hp]
    have he : periodicOrbit σ x = periodicOrbit σ y := congrArg Subtype.val e
    exact he.symm ▸ self_mem_periodicOrbit (σ.injective.mem_periodicPts y)
  · rintro ⟨n,rfl⟩
    exact Subtype.ext (periodicOrbit_apply_iterate_eq hp n).symm

theorem orbCount [Fintype X] (σ : Perm X) (q : ℕ) :
    (∏ x, (q:ℝ)^((1:ℝ)/minimalPeriod σ x)) =
      (q:ℝ) ^ (Nat.card (Set.range (periodicOrbit σ))) := by
  classical
  let Y := ↥(Set.range (periodicOrbit σ))
  let _ := Fintype.ofFinite Y
  rw [Nat.card_eq_fintype_card, ← Fintype.prod_fiberwise (orb σ)]
  have er : (q:ℝ) ^ card Y = ∏ _ : Y, (q:ℝ) := by simp
  rw [er]
  refine Finset.prod_congr rfl ?_
  intro y _
  obtain ⟨x,rfl⟩ : ∃ x, orb σ x = y := by
    obtain ⟨x,hx⟩ := y.property
    exact ⟨x,Subtype.ext hx⟩
  have hp := σ.injective.mem_periodicPts x
  have hn := minimalPeriod_pos_of_mem_periodicPts hp
  let e : Fin (minimalPeriod σ x) → {r // orb σ r = orb σ x} :=
    fun i => ⟨(σ : X → X)^[i.val] x, ((orbEq _ _ _).mpr ⟨_,rfl⟩).symm⟩
  have hi : Injective e := fun i j h => Fin.ext
    (iterate_injOn_Iio_minimalPeriod i.isLt j.isLt (congrArg Subtype.val h))
  have hu : Surjective e := by
    rintro ⟨r,hr⟩
    obtain ⟨i,rfl⟩ := (orbEq _ _ _).mp hr.symm
    exact ⟨⟨_,Nat.mod_lt i hn⟩,Subtype.ext iterate_mod_minimalPeriod_eq⟩
  rw [← (Equiv.ofBijective e ⟨hi,hu⟩).prod_comp]
  change (∏ i : Fin (minimalPeriod σ x),
    (q:ℝ)^((1:ℝ)/minimalPeriod σ ((σ : X → X)^[i.val] x))) = _
  simp only [minimalPeriod_apply_iterate hp,Finset.prod_const,Finset.card_univ,card_fin]
  rw [← Real.rpow_mul_natCast (by positivity),div_mul_cancel₀ _ (by positivity),Real.rpow_one]

theorem colorCount [Fintype X] [Fintype C] [DecidableEq X] [DecidableEq C] (σ : Perm X) :
    (∏ x, (card C:ℝ)^((1:ℝ)/minimalPeriod σ x)) =
      ∑ u : X → C, if u ∘ σ = u then (1:ℝ) else 0 := by
  classical
  let Y := ↥(Set.range (periodicOrbit σ))
  let _ := Fintype.ofFinite Y
  let e : (Y → C) → {u : X → C // u ∘ σ = u} := fun f =>
    ⟨f ∘ orb σ,funext fun x => congrArg f ((orbEq _ _ _).mpr ⟨1,rfl⟩).symm⟩
  have h : Surjective (orb σ) := by
    intro y
    obtain ⟨x,hx⟩ := y.property
    exact ⟨x,Subtype.ext hx⟩
  have hi : Injective e := by
    intro f g he
    funext y
    obtain ⟨x,rfl⟩ := h y
    exact congrFun (congrArg Subtype.val he) x
  have hu : Surjective e := by
    rintro ⟨u,hu⟩
    choose r hr using h
    refine ⟨fun y => u (r y),Subtype.ext (funext fun x => ?_)⟩
    change u (r (orb σ x)) = u x
    obtain ⟨i,hi⟩ := (orbEq _ _ _).mp (hr (orb σ x)).symm
    rw [← hi]
    clear hi
    induction i with
    | zero => rfl
    | succ i ih => rw [iterate_succ_apply',show ∀ z, u (σ z) = u z from congrFun hu,ih]
  have hc := Fintype.card_congr (Equiv.ofBijective e ⟨hi,hu⟩)
  rw [Fintype.card_fun,Fintype.card_subtype (fun u : X → C => u ∘ σ = u)] at hc
  rw [orbCount,Nat.card_eq_fintype_card,← Nat.cast_pow,hc,← Finset.sum_filter]
  simp

def Spec [Fintype I] [Fintype A] [Fintype J] [DecidableEq J] [DecidableEq A]
    (s : I → A → A) (v : J → A → ℝ) (d : J → ℝ) :=
  (∀ i j, ∑ x, v i x * v j x = if i = j then 1 else 0) ∧
  (∀ x y, ∑ i, v i x * v i y = if x = y then 1 else 0) ∧
  ∀ i x, (∑ e, (v i x - v i (s e x))) = d i * v i x

theorem spectrum [Fintype I] [Fintype A] [DecidableEq A]
    (s : I → A → A) (hs : ∀ e, Involutive (s e)) :
    ∃ (v : A → A → ℝ) (d : A → ℝ), Spec s v d := by
  classical
  let L : Module.End ℝ (EuclideanSpace ℝ A) :=
    { toFun := fun u => WithLp.toLp 2 fun x => ∑ e, (u x - u (s e x))
      map_add' := by
        intro u v
        ext x
        change ∑ e, (u x + v x - (u (s e x) + v (s e x))) =
          (∑ e, (u x - u (s e x))) + ∑ e, (v x - v (s e x))
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      map_smul' := by
        intro a u
        ext x
        change ∑ e, (a*u x - a*u (s e x)) = a * ∑ e, (u x - u (s e x))
        simp only [Finset.mul_sum,mul_sub] }
  have sym : L.IsSymmetric := by
    intro u v
    simp only [PiLp.inner_apply,Real.inner_apply]
    change (∑ x, (∑ e, (u x-u (s e x)))*v x) = ∑ x, u x * ∑ e, (v x - v (s e x))
    simp only [Finset.sum_mul,Finset.mul_sum,mul_sub,sub_mul,Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm,Finset.sum_comm (f := fun x e => u x * v (s e x))]
    exact Finset.sum_congr rfl fun e _ =>
      Fintype.sum_equiv (hs e).toPerm _ _ fun x => by simp [(hs e) x]
  let b := (sym.eigenvectorBasis finrank_euclideanSpace).reindex (Fintype.equivFin A).symm
  refine ⟨fun i => ⇑(b i), fun i => sym.eigenvalues finrank_euclideanSpace (Fintype.equivFin A i), ?_,?_,?_⟩
  · intro i j
    simpa only [PiLp.inner_apply,Real.inner_apply] using (orthonormal_iff_ite.mp b.orthonormal i j)
  · intro x y
    have he := b.sum_inner_mul_inner (EuclideanSpace.single x 1) (EuclideanSpace.single y 1)
    simpa [EuclideanSpace.inner_single_left,EuclideanSpace.inner_single_right,
      eq_comm] using he
  · intro i x
    have he := sym.apply_eigenvectorBasis finrank_euclideanSpace (Fintype.equivFin A i)
    have hb : L (b i) = sym.eigenvalues finrank_euclideanSpace (Fintype.equivFin A i) • b i := by
      simpa only [b,OrthonormalBasis.reindex_apply,Equiv.symm_symm,RCLike.ofReal_real_eq_id,id_eq] using he
    change L (b i) x = _
    rw [hb]
    rfl

noncomputable def cost [Fintype I] [Fintype A] (s : I → A → A) (f : A → ℝ) : ℝ :=
  ∑ e, ∑ x, (f x - f (s e x))^2/2

noncomputable def dot [Fintype A] (f g : A → ℝ) := ∑ x, f x * g x

noncomputable def heat [Fintype J] (t : ℝ) (d : J → ℝ) := ∑ i, Real.exp (-t*d i)

theorem costEq [Fintype I] [Fintype A] {s : I → A → A} (hs : ∀ e, Involutive (s e))
    (f : A → ℝ) : cost s f = ∑ x, f x * ∑ e, (f x - f (s e x)) := by
  unfold cost
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (f := fun x e => f x * (f x - f (s e x)))]
  apply Finset.sum_congr rfl
  intro e _
  have h : ∑ x, (f (s e x)^2/2 - f x^2/2) = 0 := by
    rw [Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (Equiv.sum_comp (hs e).toPerm (fun x => f x^2/2))
  rw [← add_zero (∑ x, f x * (f x - f (s e x))), ← h, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem costMono [Fintype I] [Fintype A] [Fintype B]
    {s : I → A → A} {r : B → A → A} (e : B ↪ I) (h : ∀ b, r b = s (e b)) (f : A → ℝ) :
    cost r f ≤ cost s f := by
  classical
  unfold cost
  simp_rw [h]
  let g := fun i => ∑ x, (f x - f (s i x))^2/2
  change ∑ b, g (e b) ≤ ∑ i, g i
  rw [← Finset.sum_map]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
    Finset.sum_nonneg fun _ _ => by positivity

section
variable [Fintype I] [Fintype A] [Fintype J] [DecidableEq J] [DecidableEq A]
    {s : I → A → A} {v : J → A → ℝ} {d : J → ℝ}

theorem normal (h : Spec s v d) (i : J) : dot (v i) (v i) = 1 := by
  simpa [dot] using h.1 i i

theorem energy (h : Spec s v d) (hs : ∀ e, Involutive (s e)) (i : J) :
    cost s (v i) = d i := by
  rw [costEq hs]
  simp_rw [h.2.2]
  calc
    _ = d i * dot (v i) (v i) := by
      unfold dot
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [normal h,mul_one]

theorem expansion (h : Spec s v d) (f : A → ℝ) (x : A) :
    (∑ i, dot f (v i) * v i x) = f x := by
  simp only [dot,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,h.2.1]
  simp

theorem parseval (h : Spec s v d) (f : A → ℝ) :
    (∑ i, dot f (v i)^2) = dot f f := by
  calc
    _ = ∑ i, ∑ x, f x * (dot f (v i) * v i x) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sq]
      conv_lhs => lhs; unfold dot
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum,expansion h]
      rfl

theorem diagonal (h : Spec s v d) (hs : ∀ e, Involutive (s e)) (f : A → ℝ) :
    (∑ i, dot f (v i)^2*d i) = cost s f := by
  rw [costEq hs]
  calc
    _ = ∑ i, ∑ x, f x * (dot f (v i) * ∑ e, (v i x - v i (s e x))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sq]
      conv_lhs => lhs; lhs; unfold dot
      rw [Finset.sum_mul,Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => by rw [h.2.2]; ring
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [mul_sub,Finset.sum_sub_distrib,expansion h]

end

theorem del [Fintype A] [Fintype B] [Fintype I] [Fintype J] [Fintype X]
    [DecidableEq A] [DecidableEq J] [DecidableEq X]
    {s : I → A → A} {r : B → A → A}
    {v : J → A → ℝ} {d : J → ℝ} {u : X → A → ℝ} {a : X → ℝ}
    (hv : Spec s v d) (hu : Spec r u a) (hs : ∀ e, Involutive (s e))
    (e : B ↪ I) (h : ∀ b, r b = s (e b)) {t : ℝ} (ht : 0 ≤ t) :
    heat t d ≤ heat t a := by
  have hr : ∀ b, Involutive (r b) := fun b => (h b).symm ▸ hs (e b)
  have one (j : J) : Real.exp (-t*d j) ≤
      ∑ i, dot (v j) (u i)^2 * Real.exp (-t*a i) := by
    have hle : cost r (v j) ≤ d j := (costMono e h _).trans_eq (energy hv hs _)
    have hh : ∑ i, dot (v j) (u i)^2 = 1 := (parseval hu _).trans (normal hv _)
    have ht' : ∑ i, dot (v j) (u i)^2 • (-t*a i) = -t * cost r (v j) := by
      rw [← diagonal hu hr,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul]; ring
    refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hle (neg_nonpos.mpr ht))).trans ?_
    rw [← ht']
    exact convexOn_exp.map_sum_le (fun i _ => sq_nonneg _) hh (fun _ _ => Set.mem_univ _)
  apply le_trans (Finset.sum_le_sum (s := Finset.univ) fun j _ => one j)
  rw [Finset.sum_comm]
  refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
  have hh (j : J) : dot (v j) (u i) = dot (u i) (v j) :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp_rw [hh,← Finset.sum_mul,parseval hv,normal hu,one_mul]

def net (τ : I → Perm X) {n : ℕ} (p : Fin n → I) : Perm X :=
  (List.finRange n).foldl (fun a i => a.trans (τ (p i))) 1

def turn (C : Type) (τ : I → Perm X) (e : I) (x : X → C) := x ∘ τ e

theorem snoc (τ : I → Perm X) {n : ℕ} (p : Fin n → I) (i : I) :
    net τ ((Fin.snocEquiv (fun _ : Fin (n+1) => I)) (i,p)) = (net τ p).trans (τ i) := by
  simp only [net,List.finRange_succ_last,List.foldl_append,List.foldl_map,
    List.foldl_cons,List.foldl_nil,Fin.snocEquiv_apply,Fin.snoc_castSucc,Fin.snoc_last]

section
variable [Fintype I] [Fintype X] [Fintype C] [DecidableEq X] [DecidableEq C]
    [Fintype J] [DecidableEq J] {τ : I → Perm X} {v : J → (X → C) → ℝ} {d : J → ℝ}

theorem propStep (h : Spec (turn C τ) v d) (i : J) (n : ℕ) (x : X → C) :
    (∑ p : Fin n → I, v i (x ∘ net τ p)) = ((card I:ℝ)-d i)^n * v i x := by
  induction n generalizing x with
  | zero => simp [net]
  | succ n ih =>
    rw [← (Fin.snocEquiv (fun _ : Fin (n+1) => I)).sum_comp,
      Fintype.sum_prod_type]
    simp only [snoc]
    change ∑ e, ∑ p : Fin n → I, v i (turn C τ e x ∘ net τ p) = _
    simp_rw [ih]
    rw [← Finset.mul_sum, pow_succ, mul_assoc]
    have he := h.2.2 i x
    simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at he
    congr 1
    linarith

theorem trStep (h : Spec (turn C τ) v d) (n : ℕ) :
    (∑ p : Fin n → I, ∏ x, (card C:ℝ)^((1:ℝ)/minimalPeriod (net τ p) x)) =
      ∑ i, ((card I:ℝ)-d i)^n := by
  simp_rw [colorCount (C := C),← h.2.1]
  rw [Finset.sum_comm]
  calc
    _ = ∑ x, ∑ i, (((card I:ℝ)-d i)^n * v i x) * v i x := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul,propStep h]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp_rw [mul_assoc,← Finset.mul_sum]
      rw [show (∑ x, v i x * v i x) = 1 from normal h i,mul_one]

theorem poisson (h : Spec (turn C τ) v d) (t : ℝ) :
    Real.exp (-(card I:ℝ)*t) *
      (∑' n : ℕ, t^n/(n.factorial:ℝ) *
        (∑ p : Fin n → I, ∏ x, (card C:ℝ)^((1:ℝ)/minimalPeriod (net τ p) x))) =
      heat t d := by
  have hh : HasSum (fun n : ℕ => ∑ i, (t*((card I:ℝ)-d i))^n/(n.factorial:ℝ))
      (∑ i, Real.exp (t*((card I:ℝ)-d i))) := by
    rw [Real.exp_eq_exp_ℝ]
    exact hasSum_sum fun _ _ => NormedSpace.expSeries_div_hasSum_exp _
  have he (n : ℕ) : t^n/(n.factorial:ℝ) *
      (∑ p : Fin n → I, ∏ x, (card C:ℝ)^((1:ℝ)/minimalPeriod (net τ p) x)) =
      ∑ i, (t*((card I:ℝ)-d i))^n/(n.factorial:ℝ) := by
    rw [trStep h,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [mul_pow]; ring
  simp_rw [he]
  rw [hh.tsum_eq,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← Real.exp_add]; congr 1; ring

end

theorem lower [Fintype I] [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype J] [DecidableEq J] {s : I → A → A} {v : J → A → ℝ} {d : J → ℝ}
    (h : Spec s v d) (hs : ∀ e, Involutive (s e)) (t : ℝ) : 1 ≤ heat t d := by
  have hex : ∃ i, ∑ x, v i x ≠ 0 := by
    by_contra! hh
    have he := expansion h (fun _ => 1) (Classical.arbitrary A)
    simp [dot,hh] at he
  obtain ⟨i,hi⟩ := hex
  have hd : d i = 0 := by
    apply (mul_eq_zero.mp (show d i * (∑ x, v i x) = 0 from ?_)).resolve_right hi
    rw [Finset.mul_sum]
    simp_rw [← h.2.2]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun e _ => by
      rw [Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr (Equiv.sum_comp (hs e).toPerm (v i)).symm
  apply le_trans _ (Finset.single_le_sum (f := fun j => Real.exp (-t*d j))
    (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ i))
  simp [hd]


variable {Z Y : Type}

section
variable [Fintype B] [DecidableEq B] [Fintype Z]

noncomputable def tensor [DecidableEq Z] (v : J → A → ℝ) (i : (B → J) × Z) (x : (B → A) × Z) : ℝ :=
  if i.2 = x.2 then ∏ b, v (i.1 b) (x.1 b) else 0

theorem tensorOrth [Fintype A] [DecidableEq Z] [DecidableEq J] (v : J → A → ℝ) (h : ∀ i j, ∑ x, v i x * v j x = if i = j then 1 else 0)
    (i j : (B → J) × Z) :
    ∑ x, tensor v i x * tensor v j x = if i = j then 1 else 0 := by
  classical
  obtain ⟨i,z⟩ := i
  obtain ⟨j,w⟩ := j
  rw [Fintype.sum_prod_type]
  by_cases ez : z = w
  · subst w
    simp only [tensor,ite_mul,zero_mul,mul_ite,mul_zero,ite_true,
      Finset.sum_ite_eq,Finset.mem_univ,Prod.mk.injEq,and_true]
    simp_rw [← Finset.prod_mul_distrib, ← Fintype.prod_sum (κ := fun _ : B => A) (fun b x => v (i b) x * v (j b) x),h]
    by_cases hh : i = j
    · simp [hh]
    · obtain ⟨b,hb⟩ := Function.ne_iff.mp hh
      rw [ite_eq_right hh]
      exact Finset.prod_eq_zero (Finset.mem_univ b) (ite_eq_right hb)
  · simp [tensor,ite_mul,mul_ite,ez]

theorem tensorHeat [Fintype J] (d : J → ℝ) (t : ℝ) :
    heat t (fun i : (B → J) × Z => ∑ b, d (i.1 b)) = (card Z : ℝ)*heat t d ^ card B := by
  unfold heat
  rw [Fintype.sum_prod_type]
  simp only [Finset.mul_sum,Real.exp_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [← Finset.mul_sum, ← Fintype.prod_sum (κ := fun _ : B => J) (fun _ j => Real.exp (-t * d j))]
  simp


theorem multi [Fintype I] [Fintype Y] [DecidableEq Y] [Fintype A] [Fintype J]
    [DecidableEq A] [DecidableEq J] [DecidableEq Z]
    {s : I → A → A} {v : J → A → ℝ} {d : J → ℝ} (h : Spec s v d)
    (e : Y ≃ (B → A) × Z) (r : B × I → Y → Y)
    (he : ∀ b j x, (e (r (b,j) x)).1 b = s j ((e x).1 b))
    (hne : ∀ b j x c, c ≠ b → (e (r (b,j) x)).1 c = (e x).1 c)
    (hz : ∀ b j x, (e (r (b,j) x)).2 = (e x).2) :
    Spec r (fun i x => tensor v i (e x)) (fun i => ∑ b, d (i.1 b)) := by
  refine ⟨?_,?_,?_⟩
  · intro i j
    rw [← tensorOrth v h.1 i j]
    exact e.sum_comp (fun x => tensor v i x * tensor v j x)
  · intro x y
    have ht := tensorOrth (fun x i => v i x) h.2.1 (e x) (e y)
    simp only [e.injective.eq_iff] at ht
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ht
    simp only [tensor,eq_comm]
  · intro i x
    rw [Fintype.sum_prod_type,Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hh : i.2 = (e x).2
    · let p := ∏ c ∈ Finset.univ.erase b, v (i.1 c) ((e x).1 c)
      have hu (j : I) :
          tensor v i (e (r (b,j) x)) = v (i.1 b) (s j ((e x).1 b)) * p := by
        simp only [tensor,hz,hh,ite_true]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ b),he]
        congr 1
        exact Finset.prod_congr rfl fun c hc => by rw [hne _ _ _ _ (Finset.mem_erase.mp hc).1]
      have hw : tensor v i (e x) = v (i.1 b) ((e x).1 b) * p := by
        simp only [tensor,hh,ite_true]
        exact (Finset.mul_prod_erase _ _ (Finset.mem_univ b)).symm
      simp_rw [hu,hw,← sub_mul,← Finset.sum_mul,h.2.2,mul_assoc]
    · simp [tensor,hz,hh]

end

def path (k : ℕ) (j : Fin k) : Perm (Fin (k+1)) := swap j.castSucc j.succ

theorem invol (C : Type) {τ : I → Perm X} (h : ∀ i x, τ i (τ i x) = x) :
    ∀ i, Involutive (turn C τ i) := fun i x => funext fun a => congrArg x (h i a)

theorem paths [Fintype I] [Fintype B] [Fintype X] [Fintype C] [Fintype J]
    [DecidableEq X] [DecidableEq C] [DecidableEq J] {k r : ℕ}
    {τ : I → Perm X} {v : J → (X → C) → ℝ} {d : J → ℝ}
    (hv : Spec (turn C τ) v d) (hs : ∀ i, Involutive (turn C τ i))
    {a : (Fin (k+1) → C) → ℝ} {u : (Fin (k+1) → C) → (Fin (k+1) → C) → ℝ}
    (hu : Spec (turn C (path k)) u a) (p : B × Fin (k+1) ↪ X) (E : B × Fin k ↪ I)
    (hr : card B * (k+1) + r = card X)
    (he : ∀ b j, τ (E (b,j)) = swap (p (b,j.castSucc)) (p (b,j.succ))) {t : ℝ} (ht : 0 ≤ t) :
    heat t d ≤ (card C:ℝ)^r * heat t a ^ card B := by
  classical
  let Z := {x : X // x ∉ Set.range p}
  let F : (B × Fin (k+1)) ⊕ Z ≃ X :=
    (sumCongr (Equiv.ofInjective p p.injective) (Equiv.refl Z)).trans
      (Equiv.sumCompl (· ∈ Set.range p))
  let e : (X → C) ≃ (B → Fin (k+1) → C) × (Z → C) :=
    (((F.symm.arrowCongr (Equiv.refl C)).trans (Equiv.sumArrowEquivProdArrow _ _ _))).trans
      (Equiv.prodCongr (Equiv.curry _ _ _) (Equiv.refl _))
  let R := fun i => turn C τ (E i)
  have hh : Spec R (fun i x => tensor u i (e x)) (fun i => ∑ b, a (i.1 b)) := by
    apply multi hu e
    · intro b j x
      funext l
      change x (τ (E (b,j)) (p (b,l))) = x (p (b,path k j l))
      rw [he]
      simp only [path,swap_apply_def,p.injective.eq_iff,Prod.mk.injEq,true_and]
      split_ifs <;> rfl
    · intro b j x c hc
      funext l
      change x (τ (E (b,j)) (p (c,l))) = x (p (c,l))
      simp [he,swap_apply_def,p.injective.eq_iff,hc]
    · intro b j x
      funext z
      change x (τ (E (b,j)) z.val) = x z.val
      have hz (y) : z.val ≠ p y := fun h => z.property ⟨y,h.symm⟩
      simp [he,swap_apply_def,hz]
  have hcard := Fintype.card_congr F
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,← hr] at hcard
  have hz : card Z = r := Nat.add_left_cancel hcard
  have h := del hv hh hs E (fun _ => rfl) ht
  rw [tensorHeat,Fintype.card_fun,hz,Nat.cast_pow] at h
  exact h

theorem nullFixed [Fintype I] [Fintype A] [Fintype J] [DecidableEq A] [DecidableEq J]
    {s : I → A → A} {v : J → A → ℝ} {d : J → ℝ}
    (h : Spec s v d) (hs : ∀ e, Involutive (s e)) {i : J} (hi : d i = 0) (e : I) (x : A) :
    v i (s e x) = v i x := by
  have he := (energy h hs i).trans hi
  unfold cost at he
  have h₁ := (Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)).mp he e (Finset.mem_univ _)
  have h₂ := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)).mp h₁ x (Finset.mem_univ _)
  nlinarith

theorem pathInvol (k : ℕ) : ∀ e, Involutive (turn C (path k) e) :=
  invol C (fun i x => by simp [path])

section
variable [DecidableEq C] {k : ℕ}

def hist (x : Fin (k+1) → C) (c : C) : Fin (k+2) :=
  ⟨card {j // x j = c}, Nat.lt_succ_of_le ((Fintype.card_subtype_le _).trans_eq (card_fin _))⟩

theorem histEq {x y : Fin (k+1) → C} (he : hist x = hist y) :
    ∃ σ : Perm (Fin (k+1)), x ∘ σ = y := by
  let e (c : C) : {j // y j = c} ≃ {j // x j = c} :=
    Fintype.equivOfCardEq (congrArg Fin.val (congrFun he.symm c))
  exact ⟨((Equiv.sigmaFiberEquiv y).symm.trans (Equiv.sigmaCongrRight e)).trans
    (Equiv.sigmaFiberEquiv x),funext fun j => (e (y j) ⟨j,rfl⟩).property⟩

variable [Fintype C] {a : (Fin (k+1) → C) → ℝ} {u : (Fin (k+1) → C) → (Fin (k+1) → C) → ℝ}

theorem allPerm (h : Spec (turn C (path k)) u a) (i : {i // a i = 0})
    (σ : Perm (Fin (k+1))) : ∀ x, u i.val (x ∘ σ) = u i.val x := by
  have hσ : σ ∈ Submonoid.closure (Set.range (path k)) := by
    rw [show Submonoid.closure (Set.range (path k)) = ⊤ from
      Equiv.Perm.mclosure_swap_castSucc_succ k]
    exact Submonoid.mem_top _
  induction hσ using Submonoid.closure_induction with
  | mem s hs =>
    obtain ⟨e,rfl⟩ := hs
    exact nullFixed h (pathInvol k) i.property e
  | one => exact fun _ => rfl
  | mul s t _ _ ih jt =>
    intro x
    exact (jt (x ∘ s)).trans (ih x)

theorem zeroBound (h : Spec (turn C (path k)) u a) :
    card {i // a i = 0} ≤ (k+2)^card C := by
  classical
  let Y := ↥(Set.range (hist (C := C) (k := k)))
  choose r hr using fun y : Y => y.property
  let g (i : {i // a i = 0}) (y : Y) := u i.val (r y)
  have hg (i : {i // a i = 0}) (x : Fin (k+1) → C) :
      g i ⟨hist x,x,rfl⟩ = u i.val x := by
    obtain ⟨σ,hσ⟩ := histEq (hr ⟨hist x,x,rfl⟩).symm
    exact (congrArg (u i.val) hσ.symm).trans (allPerm h i σ x)
  have li : LinearIndependent ℝ g := by
    refine Fintype.linearIndependent_iff.mpr ?_
    intro f hf i
    have eq (x : Fin (k+1) → C) : ∑ j, f j * u j.val x = 0 := by
      have h₁ := congrFun hf (⟨hist x,x,rfl⟩ : Y)
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hg,Pi.zero_apply] using h₁
    have hh : ∑ x, (∑ j, f j * u j.val x) * u i.val x = 0 := by simp [eq]
    simp only [Finset.sum_mul,mul_assoc] at hh
    rw [Finset.sum_comm] at hh
    simp only [← Finset.mul_sum,h.1,Subtype.val_injective.eq_iff] at hh
    simpa using hh
  have hh := li.fintype_card_le_finrank
  rw [Module.finrank_pi] at hh
  refine hh.trans ((Fintype.card_subtype_le _).trans_eq ?_)
  rw [Fintype.card_fun,Fintype.card_fin]

theorem pathLate (h : Spec (turn C (path k)) u a) :
    ∀ᶠ t : ℝ in atTop, heat t a ≤ ((k:ℝ) + 2)^(card C+1) := by
  classical
  have hlim : Tendsto (fun t => heat t a) atTop
      (𝓝 (∑ i, if a i = 0 then (1:ℝ) else 0)) := by
    refine tendsto_finsetSum _ fun i _ => ?_
    by_cases hi : a i = 0
    · simp [hi]
    · have hp : 0 < a i := lt_of_le_of_ne (by
        rw [← energy h (pathInvol k)]
        exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Ne.symm hi)
      simp only [hi,ite_false,neg_mul]
      exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (tendsto_id.atTop_mul_const hp))
  have hlt : (∑ i, if a i = 0 then (1:ℝ) else 0) < ((k:ℝ) + 2)^(card C+1) := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,← Fintype.card_subtype]
    have hh : (card {i // a i = 0}:ℝ) ≤ ((k:ℝ)+2)^card C := by exact_mod_cast zeroBound h
    rw [pow_succ]
    exact lt_of_le_of_lt hh (lt_mul_of_one_lt_right (by positivity) (by linarith [(Nat.cast_nonneg (α:=ℝ) k)]))
  exact (hlim.eventually (gt_mem_nhds hlt)).mono fun _ he => he.le

end

abbrev Sites (l : ℕ) := Fin 3 → ZMod (l+3)

abbrev Blocks (l k : ℕ) :=
  (ZMod (l+3) × ZMod (l+3)) × Fin ((l+3)/(k+1))

def base (l k : ℕ) (b : Blocks l k) (j : Fin (k+1)) : Sites l :=
  ![(((b.2.val * (k+1) + j.val : ℕ)) : ZMod (l+3)),b.1.1,b.1.2]

def steps (l : ℕ) (e : Sites l × Fin 3) : Perm (Sites l) :=
  swap e.1 (fun i => e.1 i + if i=e.2 then 1 else 0)

def sitesIn (l k : ℕ) : Blocks l k × Fin (k+1) ↪ Sites l := by
  refine ⟨fun x => base l k x.1 x.2,?_⟩
  rintro ⟨⟨⟨a,b⟩,c⟩,j⟩ ⟨⟨⟨a',b'⟩,c'⟩,j'⟩ h
  have ha : a = a' := congrFun h 1
  have hb : b = b' := congrFun h 2
  have bound (u : Fin ((l+3)/(k+1))) (v : Fin (k+1)) :
      u.val * (k+1) + v.val < l+3 := by
    calc
      _ < (u.val + 1) * (k+1) := by rw [Nat.succ_mul]; omega
      _ ≤ ((l+3)/(k+1)) * (k+1) := Nat.mul_le_mul_right _ u.isLt
      _ ≤ _ := Nat.div_mul_le_self _ _
  have h₀ : ((c.val * (k+1) + j.val : ℕ) : ZMod (l+3)) =
      ((c'.val * (k+1) + j'.val : ℕ) : ZMod (l+3)) := congrFun h 0
  have hn := congrArg ZMod.val h₀
  rw [ZMod.val_natCast_of_lt (bound _ _),ZMod.val_natCast_of_lt (bound _ _)] at hn
  have hc : c = c' := by
    apply Fin.ext
    rcases lt_trichotomy c.val c'.val with hlt|he|hgt
    · have hl := Nat.mul_le_mul_right (k+1) (Nat.succ_le_of_lt hlt)
      rw [Nat.succ_mul] at hl
      omega
    · exact he
    · have hl := Nat.mul_le_mul_right (k+1) (Nat.succ_le_of_lt hgt)
      rw [Nat.succ_mul] at hl
      omega
  subst a' b' c'
  have hh : j = j' := Fin.ext (Nat.add_left_cancel hn)
  rw [hh]

def edgesIn (l k : ℕ) : Blocks l k × Fin k ↪ Sites l × Fin 3 := by
  refine ⟨fun x => (sitesIn l k (x.1,x.2.castSucc),0),?_⟩
  rintro ⟨b,j⟩ ⟨c,i⟩ h
  have hh : (b,j.castSucc) = (c,i.castSucc) := (sitesIn l k).injective (congrArg Prod.fst h)
  simp_all

theorem stepEq (l k : ℕ) (b : Blocks l k) (j : Fin k) :
    steps l (edgesIn l k (b,j)) =
      swap (sitesIn l k (b,j.castSucc)) (sitesIn l k (b,j.succ)) := by
  change swap (base l k b j.castSucc)
    (fun i => base l k b j.castSucc i + if i = 0 then 1 else 0) =
      swap (base l k b j.castSucc) (base l k b j.succ)
  congr 1
  funext i
  fin_cases i <;> simp [base,add_assoc]

theorem sizeS (l : ℕ) : card (Sites l) = (l+3)^3 := by
  rw [Fintype.card_fun,ZMod.card,Fintype.card_fin]

theorem sizeB (l k : ℕ) : card (Blocks l k) = (l+3)^2*((l+3)/(k+1)) := by
  simp [Blocks,ZMod.card,sq]

theorem counts (l k : ℕ) : card (Blocks l k) * (k+1) +
    (l+3)^2*((l+3)%(k+1)) = card (Sites l) := by
  rw [sizeS,sizeB,Nat.mul_assoc,← Nat.mul_add,Nat.mul_comm ((l+3)/(k+1)),
    Nat.add_comm ((k+1)*_),Nat.mod_add_div]
  ring

noncomputable def price (q l : ℕ) (t : ℝ) :=
  Real.exp (-3*(((l+3)^3:ℕ):ℝ)*t/2) *
    ∑' n : ℕ, (t/2)^n/(n.factorial:ℝ) *
    ∑ p : Fin n → Sites l × Fin 3, ∏ x,
      (q:ℝ) ^ ((1:ℝ) / ((List.range ((l+3)^3+1)).filter (fun j =>
        decide (0<j ∧ ((net (steps l) p)^j) x = x))).headD 0)

theorem priceHeat {q l : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    {v : J → (Sites l → Fin q) → ℝ} {d : J → ℝ}
    (hv : Spec (turn (Fin q) (steps l)) v d) (t : ℝ) : price q l t = heat (t/2) d := by
  unfold price
  have hp (σ : Perm (Sites l)) (x : Sites l) :
      ((List.range ((l+3)^3+1)).filter (fun j => decide (0<j ∧ (σ^j) x = x))).headD 0 =
        minimalPeriod σ x := by rw [← sizeS l,period]
  simp_rw [hp]
  rw [← poisson hv,Fintype.card_prod,sizeS,Fintype.card_fin,Fintype.card_fin]
  push_cast
  congr 2
  ring

theorem twoBounds (q k : ℕ) (hq : 2 ≤ q) :
    ∀ᶠ t : ℝ in atTop, ∀ l, 1 ≤ price q l t ∧
      price q l t ≤ (q:ℝ)^((l+3)^2*((l+3)%(k+1))) *
        (((k:ℝ)+2)^(q+1))^card (Blocks l k) := by
  classical
  let _ : Nonempty (Fin q) := ⟨⟨0,by omega⟩⟩
  obtain ⟨u,a,hu⟩ := spectrum _ (pathInvol (C:=Fin q) k)
  have ht : Tendsto (fun t : ℝ => t / 2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  filter_upwards [ht.eventually (pathLate hu),ht.eventually (eventually_ge_atTop 0)] with t h₁ h₂
  intro l
  have hs : ∀ e, Involutive (turn (Fin q) (steps l) e) := invol _ (fun e x => by simp [steps])
  obtain ⟨v,d,hv⟩ := spectrum _ hs
  rw [priceHeat hv]
  refine ⟨lower hv hs _,?_⟩
  have hle := paths hv hs hu (sitesIn l k) (edgesIn l k) (counts l k) (stepEq l k) h₂
  rw [Fintype.card_fin] at hle h₁
  exact hle.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (zero_le_one.trans (lower hu (pathInvol k) _)) h₁ _) (by positivity))

theorem sizeLog (q k : ℕ) (hq : 2 ≤ q) :
    ∀ᶠ t : ℝ in atTop, ∀ l : ℕ, 0 ≤ Real.log (price q l t)/(((l+3)^3:ℕ):ℝ) ∧
      Real.log (price q l t)/(((l+3)^3:ℕ):ℝ) ≤
        ((k:ℝ)+1)*Real.log q/((l:ℝ)+3) +
        (2*((q:ℝ)+1))*(Real.log ((k:ℝ)+2)/((k:ℝ)+2)) := by
  filter_upwards [twoBounds q k hq] with t ht
  intro l
  obtain ⟨hlo,hhi⟩ := ht l
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hk : (1:ℝ) ≤ (k:ℝ)+2 := by linarith [(Nat.cast_nonneg (α:=ℝ) k)]
  have hp : (0:ℝ) < q := by linarith
  have hr : (0:ℝ) < (l:ℝ)+3 := by positivity
  have hv : (0:ℝ) < (((l+3)^3:ℕ):ℝ) := by positivity
  refine ⟨div_nonneg (Real.log_nonneg hlo) hv.le,?_⟩
  have h₁ := Real.log_le_log (lt_of_lt_of_le zero_lt_one hlo) hhi
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow] at h₁
  have h₂ : (((l+3)^2*((l+3)%(k+1)):ℕ):ℝ) ≤ ((l:ℝ)+3)^2*((k:ℝ)+1) := by
    exact_mod_cast Nat.mul_le_mul_left ((l+3)^2) (Nat.mod_lt (l+3) (Nat.succ_pos k)).le
  have h₃ : (card (Blocks l k):ℝ) * ((k:ℝ)+1) ≤ ((l:ℝ)+3)^3 := by
    have hc := counts l k
    rw [sizeS] at hc
    exact_mod_cast (show card (Blocks l k) * (k+1) ≤ (l+3)^3 by omega)
  refine le_trans (div_le_div_of_nonneg_right h₁ hv.le) ?_
  rw [add_div]
  apply add_le_add
  · refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ (Real.log_nonneg hq')) hv.le).trans ?_
    push_cast
    exact le_of_eq (by field_simp)
  · have h₄ : (card (Blocks l k):ℝ)*((k:ℝ)+2) ≤ 2*((l:ℝ)+3)^3 := by
      linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (card (Blocks l k))) (Nat.cast_nonneg (α:=ℝ) k)]
    have hh := mul_le_mul_of_nonneg_right h₄ (mul_nonneg
      (show 0 ≤ (q:ℝ)+1 by positivity) (Real.log_nonneg hk))
    push_cast
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith

theorem limit (q : ℕ) (hq : 2 ≤ q) (β : ℕ → ℝ) (hb : Tendsto β atTop atTop) :
    Tendsto (fun l => Real.log (price q l (β l))/(((l+3)^3:ℕ):ℝ)) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun x hx => ?_,fun ε hε => ?_⟩
  · filter_upwards [hb.eventually (sizeLog q 0 hq)] with l h
    exact lt_of_lt_of_le hx (h l).1
  · have h₀ (a : ℝ) : Tendsto (fun k : ℕ => (k:ℝ) + a) atTop atTop :=
      tendsto_atTop_add_const_right _ a tendsto_natCast_atTop_atTop
    have h₁ : Tendsto (fun k : ℕ => (2*((q:ℝ)+1)) *
        (Real.log ((k:ℝ)+2)/((k:ℝ)+2))) atTop (𝓝 0) := by
      simpa only [Function.comp_def,id_eq,mul_zero] using
        (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (h₀ 2)).const_mul (2*((q:ℝ)+1))
    obtain ⟨k,hk⟩ := (h₁.eventually (gt_mem_nhds (half_pos hε))).exists
    have h₂ : Tendsto (fun l : ℕ => ((k:ℝ)+1)*Real.log q/((l:ℝ)+3)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (h₀ 3)
    filter_upwards [hb.eventually (sizeLog q k hq),h₂.eventually (gt_mem_nhds (half_pos hε))] with l hl hu
    exact lt_of_le_of_lt (hl l).2 ((add_lt_add hu hk).trans_eq (add_halves ε))

end U05FerroPath

theorem Conjectures.EdgePublic.FerroCycleTiltSubextensiveCost : (by
  classical
  exact (let X := fun l : ℕ => Fin 3 → ZMod (l+3)
let E := fun l : ℕ => X l × Fin 3
let V := fun l : ℕ => (l+3)^3
let tip := fun {l : ℕ} (e : E l) => fun i : Fin 3 => e.1 i + if i=e.2 then 1 else 0
let net := fun {l n : ℕ} (e : Fin n → E l) =>
 (List.finRange n).foldl (fun (a : Equiv.Perm (X l)) i => a.trans (Equiv.swap (e i).1 (tip (e i)))) 1
let len := fun {l : ℕ} (σ : Equiv.Perm (X l)) (x : X l) =>
 ((List.range (V l+1)).filter (fun j => decide (0<j ∧ (σ^j) x = x))).headD 0
let wt := fun {l : ℕ} (h : ℝ) (σ : Equiv.Perm (X l)) =>
 ∏ x, (2*Real.cosh (h*(len σ x:ℝ)/2))^((1:ℝ)/len σ x)
let tot := fun (l : ℕ) (β : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 ∑' n : ℕ, (β/2)^n/(n.factorial:ℝ)*(∑ e : Fin n → E l, f (net e))
let av := fun (l : ℕ) (β h : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 tot l β (fun σ => wt h σ*f σ)/tot l β (wt h)

let R := fun l : ℕ => (l:ℝ)+3
let gap := fun l => 1-Real.cos (2*Real.pi/R l)
let bg := fun (l : ℕ) (t : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 Real.exp (-3*(V l:ℝ)*t/2)*tot l t f
let Z := fun l t => bg l t (wt 0)

let weight := fun {l : ℕ} (q : ℕ) (σ : Equiv.Perm (X l)) =>
 ∏ x, (q:ℝ)^((1:ℝ)/len σ x)

∀ q : ℕ, 2 ≤ q → ∀ β : ℕ → ℝ, (∀ l, 0 < β l) → Filter.Tendsto β Filter.atTop Filter.atTop →
 Filter.Tendsto (fun l => Real.log (bg l (β l) (weight q))/(V l:ℝ)) Filter.atTop (nhds 0))) := by
  exact fun q hq β _ hb => U05FerroPath.limit q hq β hb
