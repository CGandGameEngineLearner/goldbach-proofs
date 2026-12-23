import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Data.ZMod.Basic


/- Singularitree, version 1.0.0. 4.24.0 and Mathlib v4.24.0. -/
namespace IngletonScore
open Finset

/-! ### Finite alphabets -/
section
abbrev F := ZMod 5
abbrev W (n : ℕ) := Fin n → F
theorem fcard : Fintype.card F = 5 := ZMod.card _
theorem wcard (n : ℕ) : Fintype.card (W n) = 5^n := by
  rw [Fintype.card_fun, fcard, Fintype.card_fin]
theorem mulcancel5 : ∀ a b c : F, a ≠ 0 → b*a = c*a → b = c := by decide
end

/-! ### Five weights and a heavy type -/
section
noncomputable def L (a : ℕ) := Real.log (a : ℝ)
theorem lm {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : L (a*b) = L a + L b := by
  unfold L
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
theorem lp (a b : ℕ) : L (a^b) = (b:ℝ)*L a := by
  unfold L
  rw [Nat.cast_pow, Real.log_pow]
theorem ll {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) : L a ≤ L b :=
  Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast hab)
theorem llt {a b : ℕ} (ha : 0 < a) (hab : a < b) : L a < L b :=
  Real.log_lt_log (by exact_mod_cast ha) (by exact_mod_cast hab)
theorem l2 : 0 < L 2 := Real.log_pos (by norm_num)
def u (i : F) : F := if i=1 ∨ i=2 then 1 else if i=3 then 4 else 0
def v (i : F) := u (-i)
def p (i : F) := u i + v i
def wt (i : F) : ℕ := if i=0 then 72 else if i=1 ∨ i=4 then 21 else 1
def q (i : F) : ℕ := if i=0 then 93 else if i=1 then 22 else if i=4 then 1 else 0
def r (i : F) : ℕ := if i=0 then 74 else if i=1 then 42 else 0
theorem diff5 : ∀ i : F, u i - v i = i := by decide
theorem localcert : ∀ i : F, 1008 * 116^11 * (wt i)^14 ≤
    1000 * (q (u i))^10 * (q (v i))^10 * (r (p i))^5 := by decide
theorem wtSum : ∑ i, wt i = 116 := by decide
theorem qSum : ∑ i, q i = 116 := by decide
theorem rSum : ∑ i, r i = 116 := by decide
theorem wpos : ∀ i, 0 < wt i := by decide
theorem upos : ∀ i, 0 < q (u i) := by decide
theorem vpos : ∀ i, 0 < q (v i) := by decide
theorem ppos : ∀ i, 0 < r (p i) := by decide
variable {n : ℕ}
def mass (a : F → ℕ) (x : W n) := ∏ i, a (x i)
def coords (a : F → F) (x : W n) : W n := fun i => a (x i)
def typ (x : W n) (j : F) : Fin (n+1) :=
  ⟨#{i | x i = j}, Nat.lt_succ_of_le (by simpa using card_filter_le univ (fun i => x i = j))⟩
theorem massSum (a : F → ℕ) (ha : ∑ i, a i = 116) (n : ℕ) :
    ∑ x : W n, mass a x = 116^n := by
  have h := Fintype.prod_sum (κ := fun _ : Fin n => F) (fun _ i => a i)
  simpa [ha, mass] using h.symm
theorem massPos (a : F → ℕ) (ha : ∀ i, 0 < a i) (x : W n) : 0 < mass a x :=
  prod_pos fun i _ => ha (x i)
theorem massType (a : F → ℕ) (x : W n) : mass a x = ∏ j, (a j)^(typ x j).val := by
  unfold mass
  rw [← prod_fiberwise univ x (fun i => a (x i))]
  refine prod_congr rfl fun j _ => ?_
  rw [prod_congr (s₂ := univ.filter (fun i => x i = j)) (g := fun _ => a j) rfl
    (fun i hi => congrArg a (mem_filter.mp hi).2), prod_const]
  rfl
theorem heavy (n : ℕ) : ∃ (T : Finset (W n)) (x : W n), x ∈ T ∧
    (∀ y ∈ T, typ y = typ x) ∧ 116^n ≤ (n+1)^5 * (#T * mass wt x) := by
  let c := F → Fin (n+1)
  let A := fun j : c => univ.filter (fun x : W n => typ x = j)
  let M := fun j : c => ∑ x ∈ A j, mass wt x
  obtain ⟨j,_,hj⟩ := exists_max_image (univ : Finset c) M univ_nonempty
  have h : 116^n ≤ (n+1)^5 * M j := by
    calc
      _ = ∑ i : c, M i := by
        unfold M A
        rw [sum_fiberwise, massSum wt wtSum]
      _ ≤ ∑ _ : c, M j := sum_le_sum hj
      _ = _ := by simp [c]
  have hne : (A j).Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty] at hn
    simp [M, hn] at h
  obtain ⟨x,hx⟩ := hne
  have same : ∀ y ∈ A j, typ y = typ x :=
    fun y hy => (mem_filter.mp hy).2.trans (mem_filter.mp hx).2.symm
  refine ⟨A j,x,hx,same,?_⟩
  have e : M j = #(A j) * mass wt x := by
    apply sum_const_nat
    intro y hy
    rw [massType, massType wt x, same y hy]
  rwa [e] at h
theorem sizeProj (T : Finset (W n)) (x : W n) (hs : ∀ y ∈ T, typ y = typ x)
    (a : F → ℕ) (b : F → F) (ha : ∑ i, a i = 116) :
    Finset.card (T.image (coords b)) * mass (a ∘ b) x ≤ 116^n := by
  rw [← massSum a ha]
  calc
    _ = ∑ z ∈ T.image (coords b), mass a z := by
      symm
      apply sum_const_nat
      intro z hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      change mass (a ∘ b) y = mass (a ∘ b) x
      rw [massType, massType (a ∘ b) x, hs y hy]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
theorem lifted (x : W n) : 1008^n * (116^n)^11 * mass wt x ^ 14 ≤
    1000^n * mass (q ∘ u) x ^ 10 * mass (q ∘ v) x ^ 10 * mass (r ∘ p) x ^ 5 := by
  have h := prod_le_prod' (s := univ) (fun i _ => localcert (x i))
  simp only [prod_mul_distrib, prod_pow, prod_const, card_univ, Fintype.card_fin] at h
  exact h
end

/-! ### Strict logarithmic slack -/
section
variable {n : ℕ}
theorem logLift (x : W n) :
    n * L 1008 + 11 * L (116^n) + 14 * L (mass wt x) ≤
    n * L 1000 + 10 * L (mass (q ∘ u) x) + 10 * L (mass (q ∘ v) x) + 5 * L (mass (r ∘ p) x) := by
  have hw := massPos wt wpos x
  have hu := massPos (q ∘ u) upos x
  have hv := massPos (q ∘ v) vpos x
  have hp := massPos (r ∘ p) ppos x
  have h := ll (by positivity) (lifted x)
  repeat rw [lm (by positivity) (by positivity)] at h
  rw [lp 1008, lp 1000, lp (116^n), lp (mass wt x), lp (mass (q ∘ u) x),
    lp (mass (q ∘ v) x), lp (mass (r ∘ p) x)] at h
  push_cast at h
  exact h
theorem logProj (T : Finset (W n)) (x : W n) (hx : x ∈ T) (hs : ∀ y ∈ T, typ y = typ x)
    (a : F → ℕ) (b : F → F) (ha : ∑ i, a i = 116) (hb : ∀ i, 0 < (a ∘ b) i) :
    L #(T.image (coords b)) + L (mass (a ∘ b) x) ≤ L (116^n) := by
  have hb' := massPos (a ∘ b) hb x
  have ht := card_pos.mpr (show (T.image (coords b)).Nonempty from ⟨_,mem_image_of_mem _ hx⟩)
  rw [← lm ht hb']
  exact ll (by positivity) (sizeProj T x hs a b ha)
theorem enough (n : ℕ) (hn : n = 262144) :
    70 * L (n+1) + 20 * L 2 < n * L 1008 - n * L 1000 := by
  have h := llt (a:=2*1000^128) (b:=1008^128) (by positivity) (by decide)
  rw [lm (by decide) (by positivity), lp, lp] at h
  have h' := ll (a:=n+1) (b:=2^19) (by omega) (by omega)
  rw [lp] at h'
  rw [hn] at *
  push_cast at *
  linarith only [h,h',l2]
noncomputable def cost (T : Finset (W n)) :=
  2*L #(T.image (coords u)) + 2*L #(T.image (coords v)) + L #(T.image (coords p))
theorem sourceExists (n : ℕ) (hn : n = 262144) :
    ∃ T : Finset (W n), 0 < #T ∧ 5*cost T + 20*L 2 < 14*L #T := by
  obtain ⟨T,x,hx,hs,h⟩ := heavy n
  have ht := card_pos.mpr (show T.Nonempty from ⟨x,hx⟩)
  have hw := massPos wt wpos x
  have h' := ll (by positivity) h
  rw [lm (by positivity) (by positivity), lp (n+1), lm ht hw] at h'
  push_cast at h'
  refine ⟨T,ht,?_⟩
  unfold cost
  linarith only [h', enough n hn, logLift x, logProj T x hx hs q u qSum upos,
      logProj T x hx hs q v qSum vpos, logProj T x hx hs r p rSum ppos]
end

/-! ### Compression with distinct differences -/
section
variable {n m : ℕ}
abbrev Mat (n m : ℕ) := Fin n → W m
def proj (f : Mat n m) (x : W n) : W m := fun j => ∑ i, f i j * x i
theorem projAdd (f : Mat n m) (x y : W n) : proj f (x+y) = proj f x + proj f y := by
  ext j
  simp [proj, mul_add, sum_add_distrib]
theorem projSub (f : Mat n m) (x y : W n) : proj f (x-y) = proj f x - proj f y := by
  ext j
  simp [proj, mul_sub, sum_sub_distrib]
def row (i : Fin n) (t : W m) : Mat n m := fun k => if k=i then t else 0
theorem rowAdd (f : Mat n m) (x : W n) (i : Fin n) (t : W m) (j : Fin m) :
    proj (f + row i t) x j = proj f x j + t j * x i := by
  simp [proj, row, add_mul, sum_add_distrib, ite_apply, ite_mul]
theorem collision (x y : W n) (h : x ≠ y) (m : ℕ) :
    Finset.card {f : Mat n m | proj f x = proj f y} * Fintype.card (W m) ≤ Fintype.card (Mat n m) := by
  obtain ⟨i,hi⟩ : ∃ i, (x-y) i ≠ 0 := by
    by_contra! h'
    exact h (sub_eq_zero.mp (funext h'))
  let C := {f : Mat n m // proj f x = proj f y}
  let ψ : C × W m → Mat n m := fun z => z.1.val + row i z.2
  have inj : Function.Injective ψ := by
    rintro ⟨a,t⟩ ⟨b,s⟩ e
    change a.val + row i t = b.val + row i s at e
    have ts : t = s := by
      funext j
      apply mulcancel5 _ _ _ hi
      have hh := congrArg (fun f => proj f (x-y) j) e
      simp only [rowAdd, projSub a.val, projSub b.val, a.property, b.property, sub_self,
        Pi.zero_apply, zero_add] at hh
      exact hh
    subst s
    exact Prod.ext (Subtype.ext (add_right_cancel e)) rfl
  simpa [C, Fintype.card_prod, Fintype.card_subtype] using Fintype.card_le_of_injective ψ inj
def bad (T : Finset (W n)) (x : W n) (m : ℕ) : Finset (Mat n m) :=
  (T.erase x).biUnion fun y => univ.filter (fun f => proj f x = proj f y)
theorem badBound (T : Finset (W n)) (x : W n) (m : ℕ) :
    Finset.card (bad T x m) * Fintype.card (W m) ≤ #T * Fintype.card (Mat n m) := by
  let C := fun y => univ.filter (fun f : Mat n m => proj f x = proj f y)
  calc
    _ ≤ (∑ y ∈ T.erase x, #(C y)) * Fintype.card (W m) :=
      Nat.mul_le_mul_right _ (card_biUnion_le (t := C))
    _ = ∑ y ∈ T.erase x, #(C y)* Fintype.card (W m) := sum_mul ..
    _ ≤ ∑ _ ∈ T.erase x, Fintype.card (Mat n m) := by
      exact sum_le_sum (fun y hy => collision x y (Ne.symm (mem_erase.mp hy).1) m)
    _ ≤ _ := by
      rw [sum_const_nat (fun _ _ => rfl)]
      exact Nat.mul_le_mul_right _ (card_le_card (erase_subset _ _))
theorem average (T : Finset (W n)) (m : ℕ) (hm : 2*#T ≤ Fintype.card (W m)) :
    ∃ f : Mat n m, 2 * #{x ∈ T | f ∈ bad T x m} ≤ #T := by
  have one (x : W n) : 2 * #(bad T x m) ≤ Fintype.card (Mat n m) := by
    apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := W m))
    calc
      _ = 2 * (#(bad T x m) * Fintype.card (W m)) := by ring
      _ ≤ 2 * (#T * Fintype.card (Mat n m)) := Nat.mul_le_mul_left 2 (badBound T x m)
      _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hm
  have s : ∑ f : Mat n m, 2 * #{x ∈ T | f ∈ bad T x m} ≤ ∑ _ : Mat n m, #T := by
    have bb (f : Mat n m) : #{x ∈ T | f ∈ bad T x m} = ∑ x ∈ T, (if f ∈ bad T x m then 1 else 0 : ℕ) := by rw [sum_boole]; rfl
    simp only [bb]
    rw [← mul_sum, sum_comm, mul_sum]
    calc
      _ ≤ ∑ _x ∈ T, Fintype.card (Mat n m) := by
        apply sum_le_sum
        intro x _
        simpa using one x
      _ = _ := by simp [mul_comm]
  obtain ⟨f,_,h⟩ := exists_le_of_sum_le univ_nonempty s
  exact ⟨f,h⟩
theorem thin (T : Finset (W n)) (m : ℕ) (hm : 2*#T ≤ Fintype.card (W m)) :
    ∃ (f : Mat n m) (S : Finset (W n)), S ⊆ T ∧ #T ≤ 2 * #S ∧ Set.InjOn (proj f) ↑S := by
  obtain ⟨f,hf⟩ := average T m hm
  let B := T.filter (fun x => f ∈ bad T x m)
  have he : #(T \ B) + #B = #T := card_sdiff_add_card_eq_card (filter_subset _ _)
  change 2 * #B ≤ #T at hf
  refine ⟨f,T \ B,sdiff_subset,by omega,?_⟩
  intro x hx y hy hxy
  by_contra hn
  apply (mem_sdiff.mp hx).2
  exact mem_filter.mpr ⟨(mem_sdiff.mp hx).1,mem_biUnion.mpr
    ⟨y,mem_erase.mpr ⟨Ne.symm hn,(mem_sdiff.mp hy).1⟩,mem_filter.mpr ⟨mem_univ _,hxy⟩⟩⟩
end

/-! ### Entropy on a uniform finite sample space -/
noncomputable section
variable {Ω E : Type} [Fintype Ω] [DecidableEq E]
def mult (X : Ω → E) (x : E) := #{i | X i = x}
/-- Shannon entropy in nats on the uniform finite sample space Ω. -/
def H (X : Ω → E) : ℝ :=
  (∑ i, (L (Fintype.card Ω) - L (mult X (X i)))) / Fintype.card Ω
theorem mpos (X : Ω → E) (i : Ω) : 0 < mult X (X i) :=
  card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
variable [Nonempty Ω]
theorem h_lower (X : Ω → E) (k : ℕ) (hk : ∀ i, mult X (X i) ≤ k) :
    L (Fintype.card Ω) - L k ≤ H X := by
  unfold H
  apply (le_div_iff₀ (by exact_mod_cast Fintype.card_pos (α:=Ω) : (0:ℝ) < Fintype.card Ω)).mpr
  calc
    _ = ∑ _ : Ω, (L (Fintype.card Ω) - L k) := by simp [mul_comm,sub_mul]
    _ ≤ _ := sum_le_sum (fun i _ => sub_le_sub_left (ll (mpos X i) (hk i)) _)
theorem h_inj (X : Ω → E) (hx : Function.Injective X) :
    H X = L (Fintype.card Ω) := by
  have he (i : Ω) : mult X (X i) = 1 := by
    have hf : univ.filter (fun j => X j = X i) = {i} := by ext j; simp [hx.eq_iff]
    rw [mult,hf,card_singleton]
  have h0 : (Fintype.card Ω : ℝ) ≠ 0 := by positivity
  simp [H,he,L,mul_div_cancel_left₀, h0]
theorem h_cover (X : Ω → E) (C : Finset E) (hc : ∀ i, X i ∈ C) : H X ≤ L #C := by
  have cpos := card_pos.mpr (show C.Nonempty from ⟨_,hc (Classical.arbitrary Ω)⟩)
  let N := (Fintype.card Ω : ℝ)
  let M := (#C : ℝ)
  have hn : 0 < N := by unfold N; positivity
  have hm : 0 < M := by unfold M; positivity
  let f := fun i => N / (M * mult X (X i))
  have fibre (x : E) : ∑ i with X i = x, f i ≤ N / M := by
    rw [sum_eq_card_nsmul (b := N / (M * mult X x))
      (fun i hi => by unfold f; rw [(mem_filter.mp hi).2]), nsmul_eq_mul]
    change (mult X x : ℝ) * _ ≤ _
    by_cases h : mult X x = 0
    · simp [h, div_nonneg hn.le hm.le]
    · have h' : (mult X x : ℝ) ≠ 0 := by exact_mod_cast h
      exact le_of_eq (by field_simp)
  have sf : ∑ i, f i ≤ N := by
    rw [← sum_fiberwise_of_maps_to (s:=univ) (t:=C) (g:=X) (fun i _ => hc i) f]
    calc
      _ ≤ ∑ _x ∈ C, N/M := sum_le_sum (fun x _ => fibre x)
      _ = N := by rw [sum_const,nsmul_eq_mul]; exact mul_div_cancel₀ _ hm.ne'
  have one (i : Ω) : L (Fintype.card Ω) - L (mult X (X i)) ≤ L #C + (f i - 1) := by
    have hmi : (0:ℝ) < mult X (X i) := by exact_mod_cast mpos X i
    have g := Real.log_le_sub_one_of_pos (show 0 < f i by unfold f; positivity)
    unfold f at g
    rw [Real.log_div hn.ne' (by positivity), Real.log_mul hm.ne' hmi.ne'] at g
    change Real.log N - _ ≤ Real.log M + (N / (M * mult X (X i)) - 1)
    unfold L
    linarith
  apply (div_le_iff₀ hn).mpr
  calc
    _ ≤ ∑ i, (L #C + (f i - 1)) := sum_le_sum (fun i _ => one i)
    _ ≤ _ := by
      rw [sum_add_distrib, sum_sub_distrib, sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul]
      change N * L #C + (_ - N * 1) ≤ L #C * N
      linarith
end

/-! ### The four random variables -/
noncomputable section
variable {Ω G : Type} [Fintype Ω] [DecidableEq G]
/-- The negative Ingleton expression, with A and B the primary pair. -/
def violation (A B C D : Ω → G) : ℝ :=
  H A + H B + H (fun x => (C x,D x)) +
  H (fun x => (A x,B x,C x)) + H (fun x => (A x,B x,D x)) -
  H (fun x => (A x,B x)) - H (fun x => (A x,C x)) - H (fun x => (A x,D x)) -
  H (fun x => (B x,C x)) - H (fun x => (B x,D x))
def joint (A B C D : Ω → G) := H (fun x => (A x,B x,C x,D x))
variable [Fintype G] [Nonempty Ω]
theorem h_pair_bound {E : Type} [DecidableEq E] (T : Finset E) (ht : T.Nonempty)
    (X Y : Ω → G) (f : G → E → G) (hf : ∀ i, ∃ t ∈ T, Y i = f (X i) t) :
    H (fun i => (X i,Y i)) ≤ L (Fintype.card G) + L #T := by
  let C := (univ ×ˢ T).image (fun z : G × E => (z.1,f z.1 z.2))
  have hc : ∀ i, (X i,Y i) ∈ C := by
    intro i
    obtain ⟨t,ht',he⟩ := hf i
    exact mem_image.mpr ⟨(X i,t),mem_product.mpr ⟨mem_univ _,ht'⟩,Prod.ext rfl he.symm⟩
  have hn := card_pos.mpr (show C.Nonempty from ⟨_,hc (Classical.arbitrary Ω)⟩)
  have hg : Nonempty G := ⟨X (Classical.arbitrary Ω)⟩
  rw [← lm Fintype.card_pos (card_pos.mpr ht)]
  apply (h_cover _ _ hc).trans
  apply ll hn
  exact card_image_le.trans (by rw [card_product,card_univ])
variable {I : Type} [Fintype I] [Nonempty I] [AddCommGroup G]
theorem h_shift_lower (X : G × I → G) (t : I → G) (he : ∀ z, X z = z.1 + t z.2) :
    L (Fintype.card G) ≤ H X := by
  have h : ∀ i, mult X (X i) ≤ Fintype.card I := by
    intro i
    rw [← card_univ]
    apply card_le_card_of_injOn Prod.snd (fun _ _ => mem_univ _)
    intro a ha b hb e
    have hh := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
    rw [he a, he b, e] at hh
    exact Prod.ext (add_right_cancel hh) e
  have g := h_lower X (Fintype.card I) h
  rw [Fintype.card_prod, lm Fintype.card_pos Fintype.card_pos, add_sub_cancel_right] at g
  exact g
theorem liftScore (U V P : Finset G) (u₁ v₁ : I → G)
    (hu : ∀ i, u₁ i ∈ U) (hv : ∀ i, v₁ i ∈ V) (hp : ∀ i, u₁ i + v₁ i ∈ P)
    (hi : Function.Injective (fun i => u₁ i - v₁ i))
    (hcost : 10*(2*L #U + 2*L #V + L #P) + L (Fintype.card G) < 29*L (Fintype.card I))
    (hg : 1 < Fintype.card G) :
    ∃ A B C D : G × I → G, 0 < joint A B C D ∧ joint A B C D / 10 < violation A B C D := by
  let A := fun x : G × I => x.1
  let B := fun x : G × I => x.1 + (u₁ x.2 + v₁ x.2)
  let C := fun x : G × I => x.1 + u₁ x.2
  let D := fun x : G × I => x.1 + v₁ x.2
  have cd : Function.Injective (fun x => (C x,D x)) := by
    intro x y he
    have e₁ : C x = C y := congrArg Prod.fst he
    have e₂ : D x = D y := congrArg Prod.snd he
    have eq : x.2 = y.2 := by
      apply hi
      change u₁ x.2 - v₁ x.2 = u₁ y.2 - v₁ y.2
      calc
        _ = C x - D x := by unfold C D; abel
        _ = C y - D y := by rw [e₁,e₂]
        _ = _ := by unfold C D; abel
    unfold C at e₁
    rw [eq] at e₁
    exact Prod.ext (add_right_cancel e₁) eq
  have abc : Function.Injective (fun x => (A x,B x,C x)) := by
    intro x y he
    simp only [Prod.mk.injEq] at he
    apply cd
    have e : ∀ z, D z = A z + B z - C z := by intro z; unfold A B C D; abel
    exact Prod.ext he.2.2 (by change D x = D y; rw [e x,e y,he.1,he.2.1,he.2.2])
  have abd : Function.Injective (fun x => (A x,B x,D x)) := by
    intro x y he
    simp only [Prod.mk.injEq] at he
    apply cd
    have e : ∀ z, C z = A z + B z - D z := by intro z; unfold A B C D; abel
    exact Prod.ext (by change C x = C y; rw [e x,e y,he.1,he.2.1,he.2.2]) he.2.2
  have j : joint A B C D = L (Fintype.card G) + L (Fintype.card I) := by
    unfold joint
    rw [h_inj _ (fun x y e => cd (congrArg (fun z : G × G × G × G => z.2.2) e)),
      Fintype.card_prod,lm Fintype.card_pos Fintype.card_pos]
  have ha := h_shift_lower A (fun _ => 0) (by intro z; simp [A])
  have hb := h_shift_lower B (fun i => u₁ i + v₁ i) (fun _ => rfl)
  let i := Classical.arbitrary I
  have hAB := h_pair_bound P ⟨_,hp i⟩ A B (· + ·) (fun x => ⟨_,hp x.2,rfl⟩)
  have hAC := h_pair_bound U ⟨_,hu i⟩ A C (· + ·) (fun x => ⟨_,hu x.2,rfl⟩)
  have hAD := h_pair_bound V ⟨_,hv i⟩ A D (· + ·) (fun x => ⟨_,hv x.2,rfl⟩)
  have hBC := h_pair_bound V ⟨_,hv i⟩ B C (· - ·)
    (fun x => ⟨_,hv x.2,by unfold B C; abel⟩)
  have hBD := h_pair_bound U ⟨_,hu i⟩ B D (· - ·)
    (fun x => ⟨_,hu x.2,by unfold B D; abel⟩)
  refine ⟨A,B,C,D,?_,?_⟩
  · rw [j]
    exact add_pos_of_pos_of_nonneg (Real.log_pos (by exact_mod_cast hg))
      (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α:=I)))
  · unfold violation
    rw [j,h_inj _ cd,h_inj _ abc,h_inj _ abd,Fintype.card_prod,lm Fintype.card_pos Fintype.card_pos]
    linarith only [ha,hb,hAB,hAC,hAD,hBC,hBD,hcost]
end

/-! ### The threshold theorem -/
noncomputable section
theorem fieldSize (t : ℕ) (ht : 0 < t) :
    ∃ m, 2*t ≤ Fintype.card (W m) ∧ Fintype.card (W m) ≤ 16*t := by
  refine ⟨(Nat.log 5 (2*t)).succ,?_⟩
  rw [wcard]
  have h := Nat.lt_pow_succ_log_self (b := 5) (by decide) (2*t)
  have e := Nat.pow_log_le_self 5 (x := 2*t) (by omega)
  rw [pow_succ] at h ⊢
  omega
theorem projectedCost {n m : ℕ} (T S : Finset (W n)) (ht : 0 < #T)
    (hs : #T ≤ 2*#S) (hm : Fintype.card (W m) ≤ 16*#T)
    (h : 5*cost T + 20*L 2 < 14*L #T) (f : Mat n m) :
    10*(2*L #((T.image (coords u)).image (proj f)) + 2*L #((T.image (coords v)).image (proj f)) +
      L #((T.image (coords p)).image (proj f))) + L (Fintype.card (W m)) < 29*L #S := by
  have hc (b : F → F) : L #((T.image (coords b)).image (proj f)) ≤ L #(T.image (coords b)) := by
    exact ll (card_pos.mpr (((card_pos.mp ht).image _).image _)) card_image_le
  have h₁ := ll ht hs
  rw [lm (by decide) (by omega)] at h₁
  have h₂ := ll Fintype.card_pos hm
  rw [lm (by decide) ht, show 16 = (2:ℕ)^4 from rfl, lp] at h₂
  push_cast at h₂
  unfold cost at h
  linarith only [h,h₁,h₂,hc u,hc v,hc p,l2]
theorem construct (n : ℕ) (T : Finset (W n)) (ht : 0 < #T)
    (h : 5*cost T + 20*L 2 < 14*L #T) :
    ∃ (m : ℕ) (S : Finset (W n)), S.Nonempty ∧
    ∃ A B C D : W m × ↥S → W m,
      0 < joint A B C D ∧ joint A B C D / 10 < violation A B C D := by
  obtain ⟨m,hm,hM⟩ := fieldSize #T ht
  obtain ⟨f,S,hst,hs,hi⟩ := thin T m hm
  have sn : S.Nonempty := card_pos.mp (by omega)
  letI : Nonempty ↥S := sn.to_subtype
  let a := fun x : ↥S => proj f (coords u x.val)
  let b := fun x : ↥S => proj f (coords v x.val)
  let R := fun t => (T.image (coords t)).image (proj f)
  have mem (t : F → F) (x : ↥S) : proj f (coords t x.val) ∈ R t :=
    mem_image_of_mem _ (mem_image_of_mem _ (hst x.property))
  have add (x : ↥S) : a x + b x ∈ R p := by
    unfold a b
    rw [← projAdd]
    exact mem p x
  have sub (x : ↥S) : a x - b x = proj f x.val := by
    unfold a b
    rw [← projSub]
    apply congrArg (proj f)
    funext j
    exact diff5 (x.val j)
  have inj : Function.Injective (fun i => a i - b i) := by
    intro x y he
    change a x - b x = a y - b y at he
    rw [sub x,sub y] at he
    exact Subtype.ext (hi x.property y.property he)
  refine ⟨m,S,sn,liftScore (R u) (R v) (R p) a b (mem u) (mem v) add inj ?_ (by omega)⟩
  rw [Fintype.card_coe]
  exact projectedCost T S ht hs hM h f
/-- Actual finite random variables on a uniform space, with positive
joint entropy and a normalized violation strictly above one tenth. -/
theorem ingleton_gt_tenth :
    ∃ (n m : ℕ) (S : Finset (W n)), S.Nonempty ∧
    ∃ A B C D : W m × ↥S → W m,
      0 < joint A B C D ∧ 1 / 10 < violation A B C D / joint A B C D := by
  obtain ⟨T,ht,h⟩ := sourceExists 262144 rfl
  obtain ⟨m,S,hs,A,B,C,D,hj,hv⟩ := construct _ T ht h
  refine ⟨262144,m,S,hs,A,B,C,D,hj,(lt_div_iff₀ hj).mpr ?_⟩
  linarith only [hv]

/-- Independent expansion in terms of Shannon mutual informations. -/
def mi {Ω G : Type} [Fintype Ω] [DecidableEq G] (A B : Ω → G) :=
  H A + H B - H (fun x => (A x,B x))
def cmi {Ω G : Type} [Fintype Ω] [DecidableEq G] (A B C : Ω → G) :=
  H (fun x => (A x,C x)) + H (fun x => (B x,C x)) - H C - H (fun x => (A x,B x,C x))
theorem sign_check {Ω G : Type} [Fintype Ω] [DecidableEq G] (A B C D : Ω → G) :
    violation A B C D = mi A B - cmi A B C - cmi A B D - mi C D := by
  unfold violation mi cmi
  ring
theorem finite_random_variables :
    ∃ (n m : ℕ) (S : Finset (W n)), S.Nonempty ∧
    ∃ A B C D : W m × ↥S → W m,
      0 < joint A B C D ∧
      1 / 10 < (mi A B - cmi A B C - cmi A B D - mi C D) / joint A B C D := by
  obtain ⟨n,m,S,hs,A,B,C,D,hj,hv⟩ := ingleton_gt_tenth
  exact ⟨n,m,S,hs,A,B,C,D,hj,by rwa [← sign_check]⟩
end

end IngletonScore

/-! ### Field -/
namespace Advance
open Finset
abbrev F := ZMod 101
abbrev W (n : ℕ) := Fin n → F
theorem fcard : Fintype.card F = 101 := ZMod.card _
theorem wcard (n : ℕ) : Fintype.card (W n) = 101^n := by
  rw [Fintype.card_fun, fcard, Fintype.card_fin]
theorem mulcancel5 (a b c : F) (ha : a ≠ 0) (h : b*a=c*a) : b=c := by
  have hp : ∀ x : F, x ≠ 0 → Nat.Coprime x.val 101 := by decide
  have hh := (ZMod.isUnit_iff_coprime _ _).mpr (hp a ha)
  rw [ZMod.natCast_zmod_val] at hh
  have e := congrArg (· * a⁻¹) h
  simpa only [mul_assoc, ZMod.mul_inv_of_unit a hh, mul_one] using e
section
variable {n m : ℕ}
abbrev Mat (n m : ℕ) := Fin n → W m
def proj (f : Mat n m) (x : W n) : W m := fun j => ∑ i, f i j * x i
theorem projAdd (f : Mat n m) (x y : W n) : proj f (x+y) = proj f x + proj f y := by
  ext j
  simp [proj, mul_add, sum_add_distrib]
theorem projSub (f : Mat n m) (x y : W n) : proj f (x-y) = proj f x - proj f y := by
  ext j
  simp [proj, mul_sub, sum_sub_distrib]
def row (i : Fin n) (t : W m) : Mat n m := fun k => if k=i then t else 0
theorem rowAdd (f : Mat n m) (x : W n) (i : Fin n) (t : W m) (j : Fin m) :
    proj (f + row i t) x j = proj f x j + t j * x i := by
  simp [proj, row, add_mul, sum_add_distrib, ite_apply, ite_mul]
theorem collision (x y : W n) (h : x ≠ y) (m : ℕ) :
    Finset.card {f : Mat n m | proj f x = proj f y} * Fintype.card (W m) ≤ Fintype.card (Mat n m) := by
  obtain ⟨i,hi⟩ : ∃ i, (x-y) i ≠ 0 := by
    by_contra! h'
    exact h (sub_eq_zero.mp (funext h'))
  let C := {f : Mat n m // proj f x = proj f y}
  let ψ : C × W m → Mat n m := fun z => z.1.val + row i z.2
  have inj : Function.Injective ψ := by
    rintro ⟨a,t⟩ ⟨b,s⟩ e
    change a.val + row i t = b.val + row i s at e
    have ts : t = s := by
      funext j
      apply mulcancel5 _ _ _ hi
      have hh := congrArg (fun f => proj f (x-y) j) e
      simp only [rowAdd, projSub a.val, projSub b.val, a.property, b.property, sub_self,
        Pi.zero_apply, zero_add] at hh
      exact hh
    subst s
    exact Prod.ext (Subtype.ext (add_right_cancel e)) rfl
  simpa [C, Fintype.card_prod, Fintype.card_subtype] using Fintype.card_le_of_injective ψ inj
def bad (T : Finset (W n)) (x : W n) (m : ℕ) : Finset (Mat n m) :=
  (T.erase x).biUnion fun y => univ.filter (fun f => proj f x = proj f y)
theorem badBound (T : Finset (W n)) (x : W n) (m : ℕ) :
    Finset.card (bad T x m) * Fintype.card (W m) ≤ #T * Fintype.card (Mat n m) := by
  let C := fun y => univ.filter (fun f : Mat n m => proj f x = proj f y)
  calc
    _ ≤ (∑ y ∈ T.erase x, #(C y)) * Fintype.card (W m) :=
      Nat.mul_le_mul_right _ (card_biUnion_le (t := C))
    _ = ∑ y ∈ T.erase x, #(C y)* Fintype.card (W m) := sum_mul ..
    _ ≤ ∑ _ ∈ T.erase x, Fintype.card (Mat n m) := by
      exact sum_le_sum (fun y hy => collision x y (Ne.symm (mem_erase.mp hy).1) m)
    _ ≤ _ := by
      rw [sum_const_nat (fun _ _ => rfl)]
      exact Nat.mul_le_mul_right _ (card_le_card (erase_subset _ _))
theorem average (T : Finset (W n)) (m : ℕ) (hm : 2*#T ≤ Fintype.card (W m)) :
    ∃ f : Mat n m, 2 * #{x ∈ T | f ∈ bad T x m} ≤ #T := by
  have one (x : W n) : 2 * #(bad T x m) ≤ Fintype.card (Mat n m) := by
    apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := W m))
    calc
      _ = 2 * (#(bad T x m) * Fintype.card (W m)) := by ring
      _ ≤ 2 * (#T * Fintype.card (Mat n m)) := Nat.mul_le_mul_left 2 (badBound T x m)
      _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hm
  have s : ∑ f : Mat n m, 2 * #{x ∈ T | f ∈ bad T x m} ≤ ∑ _ : Mat n m, #T := by
    have bb (f : Mat n m) : #{x ∈ T | f ∈ bad T x m} = ∑ x ∈ T, (if f ∈ bad T x m then 1 else 0 : ℕ) := by rw [sum_boole]; rfl
    simp only [bb]
    rw [← mul_sum, sum_comm, mul_sum]
    calc
      _ ≤ ∑ _x ∈ T, Fintype.card (Mat n m) := by
        apply sum_le_sum
        intro x _
        simpa using one x
      _ = _ := by simp [mul_comm]
  obtain ⟨f,_,h⟩ := exists_le_of_sum_le univ_nonempty s
  exact ⟨f,h⟩
theorem thin (T : Finset (W n)) (m : ℕ) (hm : 2*#T ≤ Fintype.card (W m)) :
    ∃ (f : Mat n m) (S : Finset (W n)), S ⊆ T ∧ #T ≤ 2 * #S ∧ Set.InjOn (proj f) ↑S := by
  obtain ⟨f,hf⟩ := average T m hm
  let B := T.filter (fun x => f ∈ bad T x m)
  have he : #(T \ B) + #B = #T := card_sdiff_add_card_eq_card (filter_subset _ _)
  change 2 * #B ≤ #T at hf
  refine ⟨f,T \ B,sdiff_subset,by omega,?_⟩
  intro x hx y hy hxy
  by_contra hn
  apply (mem_sdiff.mp hx).2
  exact mem_filter.mpr ⟨(mem_sdiff.mp hx).1,mem_biUnion.mpr
    ⟨y,mem_erase.mpr ⟨Ne.symm hn,(mem_sdiff.mp hy).1⟩,mem_filter.mpr ⟨mem_univ _,hxy⟩⟩⟩
end
end Advance

/-! ### Slice -/
namespace Advance
open Finset
variable {n m : ℕ}
abbrev cnt (m : ℕ) := Fintype.card (W m)
abbrev mc (n m : ℕ) := Fintype.card (Mat n m)
def crowd (m : ℕ) (U : Finset (W n)) (x : W n) :=
    (univ : Finset (Mat n m)).filter fun f =>
      6472 * #U < cnt m * #{y ∈ U | proj f x = proj f y}
theorem smallCrowd {U : Finset (W n)} (x : W n)
    (hu : 0 < #U) (hm : cnt m ≤ 808 * #U) :
    8 * #(crowd m U x) ≤ mc n m := by
  let R := fun (f : Mat n m) => #{y ∈ U | proj f x = proj f y}
  let C := fun (y : W n) => #{f : Mat n m | proj f x = proj f y}
  have eq : ∑ f, R f = ∑ y ∈ U, C y := by
    unfold R C
    simp only [card_eq_sum_ones (filter _ _), sum_filter]
    rw [sum_comm]
  have hi : ∑ f, cnt m * R f ≤ 809 * #U * mc n m := by
    rw [← mul_sum, eq, mul_sum]
    calc
      _ ≤ ∑ y ∈ U, (mc n m + if y=x then cnt m * mc n m else 0) := by
        refine sum_le_sum fun y _ => ?_
        by_cases e : y=x
        · subst y
          simp [C,mc]
        · rw [if_neg e,add_zero,mul_comm]
          exact collision x y (Ne.symm e) m
      _ ≤ _ := by
        rw [sum_add_distrib, sum_ite_eq',sum_const,nsmul_eq_mul]
        have h : (if x ∈ U then cnt m * mc n m else 0) ≤ 808 * #U * mc n m :=
          by split <;> first | exact Nat.mul_le_mul_right _ hm | exact Nat.zero_le _
        linarith
  have hh : #(crowd m U x)*(6472 * #U) ≤ 809 * #U * mc n m := by
    calc
      _ = ∑ _ ∈ crowd m U x, 6472 * #U := by simp
      _ ≤ ∑ f ∈ crowd m U x, cnt m * R f :=
        sum_le_sum fun _ hf => (mem_filter.mp hf).2.le
      _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun _ _ _ => Nat.zero_le _)).trans hi
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 809) hu)
  convert hh using 1
  ring

variable {I : Type} [DecidableEq I]
def fiber (T : Finset I) {J : Type} [DecidableEq J] (d : I → J) (i : I) := T.filter fun j => d j = d i
theorem maxfiber {J : Type} [DecidableEq J] (T : Finset I) (ht : 0 < #T) (d : I → J) :
    ∃ i ∈ T, (0 < #(fiber T d i)) ∧ ∀ j ∈ T, #(fiber T d j) ≤ #(fiber T d i) := by
  obtain ⟨i,hi,h⟩ := exists_max_image T (fun j => #(fiber T d j)) (card_pos.mp ht)
  exact ⟨i,hi,card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩,h⟩

theorem fewBad (T : Finset I) (B : I → Finset (Mat n m))
    (h : ∀ i ∈ T, 2 * #(B i) ≤ mc n m) :
    ∃ (f : Mat n m) (S : Finset I), S ⊆ T ∧ #T ≤ 2 * #S ∧ ∀ i ∈ S, f ∉ B i := by
  have e : ∑ f : Mat n m, 2 * #{x ∈ T | f ∈ B x} ≤ ∑ _ : Mat n m, #T := by
    have bb (f : Mat n m) : #{x ∈ T | f ∈ B x} = ∑ x ∈ T, (if f ∈ B x then 1 else 0 : ℕ) := by rw [sum_boole]; rfl
    simp only [bb]
    rw [← mul_sum, sum_comm, mul_sum]
    calc
      _ ≤ ∑ _x ∈ T, mc n m := by
        refine sum_le_sum fun x hx => ?_
        simpa using h x hx
      _ = _ := by simp [mul_comm,mc]
  obtain ⟨f,_,hf⟩ := exists_le_of_sum_le univ_nonempty e
  let D := T.filter fun x => f ∈ B x
  have he : #(T \ D) + #D = #T := card_sdiff_add_card_eq_card (filter_subset _ _)
  change 2 * #D ≤ #T at hf
  refine ⟨f,T \ D,sdiff_subset,by omega,?_⟩
  exact fun x hx h1 => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h1⟩)
theorem bigFiber {J : Type} [Fintype J] [DecidableEq J] (T : Finset I) (ht : 0 < #T) (d : I → J) :
    ∃ i ∈ T, #T ≤ Fintype.card J * #(fiber T d i) := by
  obtain ⟨i,hi,_,h⟩ := maxfiber T ht d
  refine ⟨i,hi,?_⟩
  calc
    _ = ∑ j : J, ∑ _ ∈ T.filter (fun x => d x = j), (1:ℕ) := by rw [sum_fiberwise];simp
    _ ≤ ∑ _ : J, #(fiber T d i) := by
      refine sum_le_sum fun j _ => ?_
      by_cases hj : (T.filter fun x => d x = j).Nonempty
      · obtain ⟨x,hx⟩ := hj
        obtain ⟨hxT,he⟩ := mem_filter.mp hx
        subst j
        simpa [fiber] using h x hxT
      · simp [not_nonempty_iff_eq_empty.mp hj]
    _ = _ := by simp
end Advance

namespace Advance
open Finset
variable {n m : ℕ} {I : Type} [DecidableEq I]
theorem sliceSmall (U : I → W n) (T S : Finset I) (h : S ⊆ T)
    (f : Mat n m) (i : I) (hc : f ∉ crowd m (T.image U) (U i))
    (hf : ∀ j ∈ S, proj f (U j) = proj f (U i)) :
    cnt m * #(S.image U) ≤ 6472 * #(T.image U) := by
  have hh : S.image U ⊆ (T.image U).filter (fun y => proj f (U i) = proj f y) := by
    intro y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact mem_filter.mpr ⟨mem_image_of_mem _ (h hj),(hf _ hj).symm⟩
  apply (Nat.mul_le_mul_left _ (card_le_card hh)).trans
  exact le_of_not_gt (fun e => hc (mem_filter.mpr ⟨mem_univ _,e⟩))

theorem firstMap (T : Finset I) (ht : 0 < #T) (U V D P : I → W n)
    (hp : ∀ i, P i = U i + V i)
    (hi : ∀ x y, D x = D y → U x = U y → x = y)
    (hi' : ∀ x y, D x = D y → V x = V y → x = y)
    (hi'' : ∀ x y, D x = D y → P x = P y → x = y) :
    ∃ (S : Finset I) (b Q : ℕ), S ⊆ T ∧ 0 < #S ∧ Set.InjOn D ↑S ∧
      0 < b ∧ (∃ i ∈ T, b = #(fiber T D i)) ∧ 8*b ≤ Q ∧ Q ≤ 808*b ∧
      Finset.card T ≤ 2*(Q*Q*#S) ∧ Q*#(S.image U) ≤ 6472*#(T.image U) ∧
      Q*#(S.image V) ≤ 6472*#(T.image V) ∧ Q*#(S.image P) ≤ 6472*#(T.image P) := by
  obtain ⟨i,hit,hb,hmx⟩ := maxfiber T ht D
  let b := #(fiber T D i)
  let m := (Nat.log 101 (8*b)).succ
  have hw : 8*b ≤ cnt m ∧ cnt m ≤ 808*b := by
    unfold cnt m
    rw [wcard]
    have h1 := Nat.lt_pow_succ_log_self (by decide : 1 < 101) (8*b)
    have h2 := Nat.pow_log_le_self 101 (x := 8*b) (by unfold b;omega)
    rw [pow_succ] at h1 ⊢
    omega
  have crowded (Y : I → W n) (hy : ∀ x y, D x = D y → Y x = Y y → x = y) (j : I) :
      8 * #(crowd m (T.image Y) (Y j)) ≤ mc n m := by
    have le : b ≤ #(T.image Y) := by
      refine card_le_card_of_injOn Y (fun x hx => mem_image_of_mem _ (mem_filter.mp hx).1) ?_
      exact fun x hx y hy' e => hy x y ((mem_filter.mp hx).2.trans (mem_filter.mp hy').2.symm) e
    exact smallCrowd _ (hb.trans_le le) (hw.2.trans (Nat.mul_le_mul_left _ le))
  let C := fun j => bad ((fiber T D j).image U) (U j) m
  let B := fun j => C j ∪ crowd m (T.image U) (U j) ∪
      crowd m (T.image V) (V j) ∪ crowd m (T.image P) (P j)
  have bound (j) (hj : j ∈ T) : 2 * #(B j) ≤ mc n m := by
    have hh : 8 * #(C j) ≤ mc n m := by
      apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α:=W m))
      have bb := badBound ((fiber T D j).image U) (U j) m
      have xx : #((fiber T D j).image U) ≤ b := card_image_le.trans (hmx j hj)
      calc
        _ = 8 * (#(C j) * cnt m) := by unfold cnt;ring
        _ ≤ 8 * (#((fiber T D j).image U) * mc n m) := Nat.mul_le_mul_left _ bb
        _ ≤ _ := by
          rw [← mul_assoc]
          exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left 8 xx).trans hw.1)
    have aux (a b c d : Finset (Mat n m)) : #(a ∪ b ∪ c ∪ d) ≤ #a+#b+#c+#d := by
      have h1 := card_union_le a b
      have h2 := card_union_le (a ∪ b) c
      have h3 := card_union_le (a ∪ b ∪ c) d
      omega
    unfold B
    linarith only [hh,crowded U hi j,crowded V hi' j,crowded P hi'' j,
      aux (C j) (crowd m (T.image U) (U j)) (crowd m (T.image V) (V j)) (crowd m (T.image P) (P j))]
  obtain ⟨f,R,hrt,hr,hgood⟩ := fewBad T B bound
  let tag := fun j => (proj f (U j),proj f (V j))
  obtain ⟨j,hj,hs⟩ := bigFiber R (by omega) tag
  let S := fiber R tag j
  have sub : S ⊆ R := filter_subset _ _
  have sub' := sub.trans hrt
  have tagEq (x) (hx : x ∈ S) : tag x = tag j := (mem_filter.mp hx).2
  have inj : Set.InjOn D ↑S := by
    intro x hx y hy ed
    apply hi x y ed
    by_contra hne
    apply hgood x (sub hx)
    apply mem_union_left
    apply mem_union_left
    apply mem_union_left
    have hy' : y ∈ fiber T D x := mem_filter.mpr ⟨sub' hy,ed.symm⟩
    exact mem_biUnion.mpr ⟨U y,mem_erase.mpr ⟨Ne.symm hne,mem_image_of_mem _ hy'⟩,
      mem_filter.mpr ⟨mem_univ _,congrArg Prod.fst ((tagEq x hx).trans (tagEq y hy).symm)⟩⟩
  have ok := hgood j hj
  simp only [B,mem_union,not_or] at ok
  rw [Fintype.card_prod] at hs
  refine ⟨S,b,cnt m,sub',card_pos.mpr ⟨j,mem_filter.mpr ⟨hj,rfl⟩⟩,inj,hb,⟨i,hit,rfl⟩,hw.1,hw.2,
    hr.trans (Nat.mul_le_mul_left _ hs),sliceSmall U T S sub' f j ok.1.1.2 ?_,
    sliceSmall V T S sub' f j ok.1.2 ?_,sliceSmall P T S sub' f j ok.2 ?_⟩
  · exact fun x hx => congrArg Prod.fst (tagEq x hx)
  · exact fun x hx => congrArg Prod.snd (tagEq x hx)
  · intro x hx
    rw [hp,hp,projAdd,projAdd]
    exact congrArg (fun z : W m × W m => z.1+z.2) (tagEq x hx)
end Advance

/-! ### Trace -/
namespace Advance
open IngletonScore Finset
def A0 : ℕ := 11168443207188818871
def B0 : ℕ := 100000000000000000000
noncomputable def target : ℝ := 11168443207188818871 / 100000000000000000000
noncomputable def eps : ℝ := 1 / 100000000000000000000
abbrev PathData := List (ℕ × ℕ × ℕ)
def upC : ℕ → ℕ → ℕ → PathData → Bool
  | 0, x, v, _ => decide (x ≤ 2^v)
  | _+1, _, _, [] => false
  | k+1, x, v, (j,y,w)::t => decide (0 < y ∧ x^256 ≤ 2^j*y ∧ v = 256^k*j+w) && upC k y w t
def dnC : ℕ → ℕ → ℕ → PathData → Bool
  | 0, x, v, _ => decide (2^v ≤ x)
  | _+1, _, _, [] => false
  | k+1, x, v, (j,y,w)::t => decide (0 < y ∧ 2^j*y ≤ x^256 ∧ v = 256^k*j+w) && dnC k y w t

theorem upProof (k x v : ℕ) (d : PathData) (hx : 0 < x) (h : upC k x v d = true) :
    256^k * L x ≤ (v:ℝ) * L 2 := by
  induction k generalizing x v d with
  | zero =>
    simp [upC] at h
    simpa [lp] using ll hx h
  | succ k ih =>
    match d with
    | [] => simp [upC] at h
    | (j,y,w)::t =>
      simp only [upC,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨hy,he,rfl⟩,hd⟩ := h
      have hh := ll (by positivity) he
      rw [lm (by positivity) hy, lp,lp] at hh
      rw [pow_succ]
      push_cast at hh ⊢
      linarith only [ih y w t hy hd,mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (256:ℝ)^k)]

theorem dnProof (k x v : ℕ) (d : PathData) (hx : 0 < x) (h : dnC k x v d = true) :
    (v:ℝ) * L 2 ≤ 256^k * L x := by
  induction k generalizing x v d with
  | zero =>
    simp [dnC] at h
    simpa [lp] using ll (by positivity) h
  | succ k ih =>
    match d with
    | [] => simp [dnC] at h
    | (j,y,w)::t =>
      simp only [dnC,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨hy,he,rfl⟩,hd⟩ := h
      have hh := ll (by positivity) he
      rw [lm (by positivity) hy, lp,lp] at hh
      rw [pow_succ]
      push_cast at hh ⊢
      linarith only [ih y w t hy hd,mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (256:ℝ)^k)]

structure Up where
  x : ℕ
  z : ℕ
  ok : 0 < x → 256^10 * L x ≤ (z:ℝ)*L 2
structure Dn where
  x : ℕ
  z : ℕ
  ok : 0 < x → (z:ℝ)*L 2 ≤ 256^10 * L x
def upper (x z : ℕ) (d : PathData) (h : upC 10 x z d = true) : Up :=
  ⟨x,z,fun hx => upProof _ _ _ _ hx h⟩
def lower (x z : ℕ) (d : PathData) (h : dnC 10 x z d = true) : Dn :=
  ⟨x,z,fun hx => dnProof _ _ _ _ hx h⟩
def nilUp : Up := ⟨0,0,by intro h;omega⟩
def test (w m : Up) (x y z t : Dn) (s : Up) : Bool := w.x == 0 ||
  decide (0 < m.x ∧ 0 < x.x ∧ 0 < y.x ∧ 0 < z.x ∧
  1*((2*B0+2*A0)*w.z + (B0-4*A0)*m.z + 5*B0*s.z) + 256^10 ≤
  1*(B0*(2*x.z + 2*y.z + z.z) + (3*B0-2*A0)*t.z))

theorem cert {w m : Up} {x y z t : Dn} {s : Up} (hw : 0 < w.x) (ht : 0 < t.x) (hs : 0 < s.x)
    (h : test w m x y z t s = true) :
    0 < m.x ∧ 0 < x.x ∧ 0 < y.x ∧ 0 < z.x ∧
   (2+2*target)*L w.x + (1-4*target)*L m.x + 5*L s.x + eps*L 2 ≤
   2*L x.x + 2*L y.x + L z.x + (3-2*target)*L t.x := by
  simp only [test,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨hm,hx,hy,hz,h⟩ := h.resolve_left hw.ne'
  refine ⟨hm,hx,hy,hz,?_⟩
  norm_num [B0,A0] at h
  have e := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr h) l2.le
  push_cast at e
  unfold eps target
  linarith only [e,w.ok hw,m.ok hm,s.ok hs,x.ok hx,y.ok hy,z.ok hz,t.ok ht]
end Advance

/-! ### Types -/
namespace Advance
open Finset
open IngletonScore (L lm lp ll l2)
abbrev Cell := F × F
abbrev Words (n : ℕ) := Fin n → Cell
def dx (a : Cell) := a.1
def ux (a : Cell) := a.2
def vx (a : Cell) := a.2-a.1
def px (a : Cell) := ux a + vx a
theorem cc : Fintype.card Cell = 10201 := by rw [Fintype.card_prod,fcard]
variable {n : ℕ}
def applyTo (b : Cell → F) (x : Words n) : W n := fun i => b (x i)
def counts (x : Words n) (j : Cell) : Fin (n+1) :=
  ⟨#{i | x i = j}, Nat.lt_succ_of_le (by simpa using card_filter_le univ (fun i => x i = j))⟩
def mass {K : Type} (a : K → ℕ) (x : Fin n → K) := ∏ i, a (x i)
theorem massSum {K : Type} [Fintype K] (a : K → ℕ) (n : ℕ) :
    ∑ x : Fin n → K, mass a x = (∑ i, a i)^n := by
  have h := Fintype.prod_sum (κ := fun _ : Fin n => K) (fun _ i => a i)
  simpa [mass] using h.symm
theorem massType (a : Cell → ℕ) (x : Words n) : mass a x = ∏ j, (a j)^(counts x j).val := by
  unfold mass
  rw [← prod_fiberwise univ x (fun i => a (x i))]
  refine prod_congr rfl fun j _ => ?_
  rw [prod_congr (s₂ := univ.filter (fun i => x i = j)) (g := fun _ => a j) rfl
    (fun i hi => congrArg a (mem_filter.mp hi).2), prod_const]
  rfl
theorem heavy (n : ℕ) (w : Cell → ℕ) (t : ℕ) (ht : 0 < t) (hs : ∑ i,w i = t) :
    ∃ T : Finset (Words n), 0 < #T ∧ ∀ x ∈ T,
      (∀ y ∈ T, counts y = counts x) ∧ t^n ≤ (n+1)^10201 * (#T * mass w x) ∧
        ∀ i, 0 < w (x i) := by
  let c := Cell → Fin (n+1)
  let A := fun j : c => univ.filter (fun x : Words n => counts x = j)
  let M := fun j : c => ∑ x ∈ A j, mass w x
  obtain ⟨j,_,hj⟩ := exists_max_image (univ : Finset c) M univ_nonempty
  have h : t^n ≤ (n+1)^10201 * M j := by
    calc
      _ = ∑ i : c, M i := by
        unfold M A
        rw [sum_fiberwise, massSum,hs]
      _ ≤ ∑ _ : c, M j := sum_le_sum hj
      _ = _ := by
        rw [sum_const,card_univ,nsmul_eq_mul]
        unfold c
        rw [Fintype.card_fun,cc,Fintype.card_fin, Nat.cast_id]
  have hpos : 0 < (n+1)^10201 * M j := lt_of_lt_of_le (by positivity) h
  have hne : (A j).Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty] at hn
    simp [M, hn] at hpos
  refine ⟨A j,card_pos.mpr hne,?_⟩
  intro x hx
  have same : ∀ y ∈ A j, counts y = counts x :=
    fun y hy => (mem_filter.mp hy).2.trans (mem_filter.mp hx).2.symm
  have e : M j = #(A j) * mass w x := by
    apply sum_const_nat
    intro y hy
    rw [massType, massType w x, same y hy]
  refine ⟨same,by rwa [e] at h,?_⟩
  intro i
  by_contra! h0
  have hh : mass w x = 0 := prod_eq_zero (mem_univ i) (Nat.eq_zero_of_le_zero h0)
  simp [e,hh] at hpos

theorem logMass (a : Cell → ℕ) (x : Words n) (ha : ∀ i, 0 < a (x i)) :
    L (mass a x) = ∑ i, L (a (x i)) := by
  unfold L mass
  rw [Nat.cast_prod,Real.log_prod]
  intro i _
  exact_mod_cast (ha i).ne'

theorem projSize (T : Finset (Words n)) (x : Words n) (hs : ∀ y ∈ T, counts y = counts x)
    (a : F → ℕ) (b : Cell → F) (s : ℕ) (ha : ∑ i, a i ≤ s) (hx : x ∈ T)
    (hp : ∀ i, 0 < a (b (x i))) :
    L #(T.image (applyTo b)) + L (mass (a ∘ b) x) ≤ n * L s := by
  have h1 := card_pos.mpr (show (T.image (applyTo b)).Nonempty from ⟨_,mem_image_of_mem _ hx⟩)
  have h2 : 0 < mass (a ∘ b) x := prod_pos fun i _ => hp i
  rw [←lm h1 h2,←lp]
  apply ll (Nat.mul_pos h1 h2)
  calc
    _ = ∑ z ∈ T.image (applyTo b), mass a z := by
      symm
      apply sum_const_nat
      intro z hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      change mass (a ∘ b) y = mass (a ∘ b) x
      rw [massType, massType (a ∘ b) x, hs y hy]
    _ ≤ ∑ z : W n, mass a z := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ ≤ _ := by rw [massSum]; exact Nat.pow_le_pow_left ha _

theorem diffSize (T : Finset (Words n)) (x : Words n) (hs : ∀ y ∈ T, counts y = counts x)
    (w : Cell → ℕ) (m : F → ℕ) (hm : ∀ d, ∑ i, w (d,i) = m d) (hx : x ∈ T)
    (hp : ∀ i, 0 < w (x i)) :
    L #{y ∈ T | applyTo dx y = applyTo dx x} + L (mass w x) ≤ L (mass (m ∘ dx) x) := by
  let R := T.filter (fun y => applyTo dx y = applyTo dx x)
  let k := fun i (a : Cell) => if a.1 = (x i).1 then w a else 0
  have h1 : 0 < #R := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  have h2 : 0 < mass w x := prod_pos fun i _ => hp i
  change L #R + _ ≤ _
  rw [←lm h1 h2]
  apply ll (Nat.mul_pos h1 h2)
  calc
    _ = ∑ y ∈ R, ∏ i, k i (y i) := by
      symm
      apply sum_const_nat
      intro y hy
      have h := mem_filter.mp hy
      calc
        _ = mass w y := by
          refine prod_congr rfl fun i _ => ?_
          exact if_pos (congrFun h.2 i)
        _ = _ := by rw [massType,massType w x,hs y h.1]
    _ ≤ ∑ y : Words n, ∏ i, k i (y i) := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ = _ := by
      rw [← Fintype.prod_sum (κ := fun _ : Fin n => Cell) k]
      refine prod_congr rfl fun i _ => ?_
      rw [Fintype.sum_prod_type]
      unfold k
      rw [sum_comm]
      simp [dx,hm]
end Advance

/-! ### Cover -/
namespace Advance
open Finset
open IngletonScore (L lm ll lp l2)
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
theorem reduceHole (H E : Finset G) (h : Fintype.card G ≤ 512 * #E) :
    ∃ t : G, 512 * #{x ∈ H | x-t ∉ E} ≤ 511 * #H := by
  let R (t : G) := #{x ∈ H | x-t ∈ E}
  have eq : ∑ t, R t = #H * #E := by
    have hh (x : G) : #{t : G | x-t ∈ E} = #E := by
      apply card_bij' (fun t _ => x-t) (fun y _ => x-y)
      · exact fun _ ht => (mem_filter.mp ht).2
      · intro y hy
        simp [hy]
      · intro t _
        abel
      · intro y _
        abel
    unfold R
    simp only [card_eq_sum_ones (filter _ _), sum_filter]
    rw [sum_comm]
    apply sum_const_nat
    intro x _
    rw [← sum_filter]
    simpa using hh x
  obtain ⟨t,_,ht⟩ := exists_max_image univ R univ_nonempty
  have large : #H ≤ 512 * R t := by
    apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α:=G))
    calc
      _ ≤ #H * (512 * #E) := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ h
      _ = 512 * ∑ i,R i := by rw [eq];ring
      _ ≤ 512 * ∑ _ : G,R t := Nat.mul_le_mul_left _ (sum_le_sum ht)
      _ = _ := by simp;ring
  have ee : R t + #{x ∈ H | x-t ∉ E} = #H := card_filter_add_card_filter_not (fun x => x-t ∈ E)
  exact ⟨t,by omega⟩

def hole (T E : Finset G) : Finset G := univ.filter (fun x => ∀ t ∈ T, x-t ∉ E)
theorem iterateCover (E : Finset G) (h : Fintype.card G ≤ 512 * #E) (k : ℕ) :
    ∃ T : Finset G, #T ≤ k ∧ #(hole T E)*512^k ≤ Fintype.card G * 511^k := by
  induction k with
  | zero => exact ⟨∅,by simp,by simp [hole]⟩
  | succ k ih =>
    obtain ⟨T,ht,he⟩ := ih
    obtain ⟨t,hg⟩ := reduceHole (hole T E) E h
    have ec : hole (insert t T) E = (hole T E).filter (fun x => x-t ∉ E) := by
      ext x
      simp [hole,and_comm]
    refine ⟨insert t T,(card_insert_le t T).trans (by omega),?_⟩
    rw [ec,pow_succ,pow_succ]
    calc
      _ = (512 * #{x ∈ hole T E | x-t ∉ E})*512^k := by ring
      _ ≤ (511 * #(hole T E))*512^k := Nat.mul_le_mul_right _ hg
      _ = 511 * (#(hole T E)*512^k) := by ring
      _ ≤ 511 * (Fintype.card G * 511^k) := Nat.mul_le_mul_left _ he
      _ = _ := by ring

theorem coverDense (E : Finset G) (h : Fintype.card G ≤ 512 * #E) (k : ℕ)
    (hk : L (Fintype.card G) < k * L 2) :
    ∃ T : Finset G, #T ≤ 512*k ∧ ∀ x : G, ∃ t ∈ T, x-t ∈ E := by
  obtain ⟨T,ht,he⟩ := iterateCover E h (512*k)
  refine ⟨T,ht,?_⟩
  intro x
  by_contra! h0
  have hh : 1 ≤ #(hole T E) := card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,h0⟩⟩
  have a : Fintype.card G < 2^k := by
    by_contra! h'
    have h₁ := ll (by positivity) h'
    rw [lp] at h₁
    exact (not_le.mpr hk) h₁
  have b : 2*511^512 ≤ (512:ℕ)^512 := by decide +kernel
  have c := Nat.pow_le_pow_left b k
  rw [mul_pow,←pow_mul,←pow_mul] at c
  have f : 512^(512*k) ≤ Fintype.card G * 511^(512*k) :=
    (Nat.le_mul_of_pos_left _ hh).trans he
  exact (not_lt.mpr (c.trans f)) (Nat.mul_lt_mul_of_pos_right a (by positivity))
end Advance

/-! ### Fill -/
namespace Advance
open Finset
open IngletonScore (L lm ll lp l2)
variable {G I : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype I] [Nonempty I]
/-- Cover all differences, enlarging the first and sum alphabets by the number of translations. -/
theorem fill (U V P : Finset G) (a b : I → G)
    (hu : ∀ i, a i ∈ U) (hv : ∀ i, b i ∈ V) (hp : ∀ i, a i + b i ∈ P)
    (hi : Function.Injective (fun i => a i - b i))
    (hd : Fintype.card G ≤ 512 * Fintype.card I)
    (hk : L (Fintype.card G) < ((2^115:ℕ):ℝ)*L 2)
    (hs : 2*L #U + 2*L #V + L #P + 372*L 2 < (3-2*target)*L (Fintype.card G)) :
    ∃ (U' P' : Finset G) (a' b' : G → G),
      (∀ i, a' i ∈ U') ∧ (∀ i, b' i ∈ V) ∧ (∀ i, a' i + b' i ∈ P') ∧
      (∀ i, a' i - b' i = i) ∧
      (2*L #U' + 2*L #V + L #P') + target*L (Fintype.card G) < (3-target)*L (Fintype.card G) := by
  let E := univ.image (fun i => a i - b i)
  have he : #E = Fintype.card I := by unfold E; rw [card_image_of_injective _ hi,card_univ]
  obtain ⟨T,ht,hcov⟩ := coverDense E (by rwa [he]) _ hk
  have rep (x : G) : ∃ t : G, ∃ i : I, t ∈ T ∧ x-t = a i - b i := by
    obtain ⟨t,htt,hx⟩ := hcov x
    obtain ⟨i,_,e⟩ := mem_image.mp hx
    exact ⟨t,i,htt,e.symm⟩
  choose t f mem eq using rep
  let J := fun Y : Finset G => (Y ×ˢ T).image (fun z => z.1+z.2)
  have inc (Y : Finset G) (y : G) (hy : y ∈ Y) (x : G) : y+t x ∈ J Y :=
    mem_image.mpr ⟨(y,t x),mem_product.mpr ⟨hy,mem x⟩,rfl⟩
  have size (Y : Finset G) (y : G) (hy : y ∈ Y) : L #(J Y) ≤ L #Y + 124*L 2 := by
    have hc : #(J Y) ≤ #Y * 2^124 := by
      apply card_image_le.trans
      rw [card_product]
      exact Nat.mul_le_mul_left _ (ht.trans (by decide +kernel))
    have hj := ll (card_pos.mpr ⟨_,inc Y y hy 0⟩) hc
    rw [lm (card_pos.mpr ⟨_,hy⟩) (by positivity),lp] at hj
    push_cast at hj
    exact hj
  refine ⟨J U,J P,fun x => a (f x)+t x, fun x => b (f x),fun x => inc U _ (hu _) x,
    fun x => hv _,?_,?_,?_⟩
  · intro x
    rw [add_right_comm]
    exact inc P _ (hp _) x
  · intro x
    calc
      _ = a (f x) - b (f x) + t x := by simp only [sub_eq_add_neg,add_right_comm (a (f x)) (t x) (-(b (f x)))]
      _ = x := by rw [← eq x,sub_add_cancel]
  · linarith only [size U _ (hu (f 0)),size P _ (hp (f 0)),hs]
end Advance

/-! ### FullTransfer -/
namespace Advance
open IngletonScore (H mult L lm ll lp l2 h_lower h_cover h_inj h_shift_lower h_pair_bound joint violation mi cmi sign_check)
open Finset
noncomputable section
variable {G : Type} [DecidableEq G] [Fintype G]
variable [AddCommGroup G]
def regular (A B C D : G × G → G) : Prop :=
  (∀ g : G, mult A g = Fintype.card G ∧ mult B g = Fintype.card G ∧
     mult C g = Fintype.card G ∧ mult D g = Fintype.card G) ∧
  Function.Bijective (fun x => (C x,D x)) ∧ mi C D = 0 ∧
  ∀ x, A x + B x = C x + D x

theorem uniformShift (X : G × G → G) (f : G → G) (h : ∀ x, X x = x.1 + f x.2)
    (g : G) : mult X g = Fintype.card G := by
  rw [← card_univ]
  unfold mult
  apply card_bij' (fun x _ => x.2) (fun y _ => (g-f y,y))
  · exact fun _ _ => mem_univ _
  · intro y _
    exact mem_filter.mpr ⟨mem_univ _,by rw [h];simp⟩
  · intro x hx
    have e := (mem_filter.mp hx).2
    rw [h] at e
    exact Prod.ext (sub_eq_of_eq_add e.symm) rfl
  · intro y _
    rfl
theorem liftAny (r : ℝ) (U V P : Finset G) (u₁ v₁ : G → G)
    (hu : ∀ i, u₁ i ∈ U) (hv : ∀ i, v₁ i ∈ V) (hp : ∀ i, u₁ i + v₁ i ∈ P)
    (hi : Function.Injective (fun i => u₁ i - v₁ i))
    (hcost : (2*L #U + 2*L #V + L #P) + r*L (Fintype.card G) < (3-r)*L (Fintype.card G))
    (hg : 1 < Fintype.card G) :
    ∃ A B C D : G × G → G, regular A B C D ∧ 0 < joint A B C D ∧ r * joint A B C D < violation A B C D := by
  let A := fun x : G × G => x.1
  let B := fun x : G × G => x.1 + (u₁ x.2 + v₁ x.2)
  let C := fun x : G × G => x.1 + u₁ x.2
  let D := fun x : G × G => x.1 + v₁ x.2
  have cd : Function.Injective (fun x => (C x,D x)) := by
    intro x y he
    have e₁ : C x = C y := congrArg Prod.fst he
    have e₂ : D x = D y := congrArg Prod.snd he
    have eq : x.2 = y.2 := by
      apply hi
      change u₁ x.2 - v₁ x.2 = u₁ y.2 - v₁ y.2
      calc
        _ = C x - D x := by unfold C D; abel
        _ = C y - D y := by rw [e₁,e₂]
        _ = _ := by unfold C D; abel
    unfold C at e₁
    rw [eq] at e₁
    exact Prod.ext (add_right_cancel e₁) eq
  have abc : Function.Injective (fun x => (A x,B x,C x)) := by
    intro x y he
    simp only [Prod.mk.injEq] at he
    apply cd
    have e : ∀ z, D z = A z + B z - C z := by intro z; unfold A B C D; abel
    exact Prod.ext he.2.2 (by change D x = D y; rw [e x,e y,he.1,he.2.1,he.2.2])
  have abd : Function.Injective (fun x => (A x,B x,D x)) := by
    intro x y he
    simp only [Prod.mk.injEq] at he
    apply cd
    have e : ∀ z, C z = A z + B z - D z := by intro z; unfold A B C D; abel
    exact Prod.ext (by change C x = C y; rw [e x,e y,he.1,he.2.1,he.2.2]) he.2.2
  have j : joint A B C D = L (Fintype.card G) + L (Fintype.card G) := by
    unfold joint
    rw [h_inj _ (fun x y e => cd (congrArg (fun z : G × G × G × G => z.2.2) e)),
      Fintype.card_prod,lm Fintype.card_pos Fintype.card_pos]
  have ha := h_shift_lower A (fun _ => 0) (by intro z; simp [A])
  have hb := h_shift_lower B (fun i => u₁ i + v₁ i) (fun _ => rfl)
  let i := Classical.arbitrary G
  have hAB := h_pair_bound P ⟨_,hp i⟩ A B (· + ·) (fun x => ⟨_,hp x.2,rfl⟩)
  have hAC := h_pair_bound U ⟨_,hu i⟩ A C (· + ·) (fun x => ⟨_,hu x.2,rfl⟩)
  have hAD := h_pair_bound V ⟨_,hv i⟩ A D (· + ·) (fun x => ⟨_,hv x.2,rfl⟩)
  have hBC := h_pair_bound V ⟨_,hv i⟩ B C (· - ·)
    (fun x => ⟨_,hv x.2,by unfold B C; abel⟩)
  have hBD := h_pair_bound U ⟨_,hu i⟩ B D (· - ·)
    (fun x => ⟨_,hu x.2,by unfold B D; abel⟩)
  refine ⟨A,B,C,D,?_,?_,?_⟩
  · refine ⟨fun g => ⟨uniformShift A (fun _ => 0) (by intro x;simp [A]) g,
        uniformShift B (fun i => u₁ i + v₁ i) (fun _ => rfl) g,
        uniformShift C u₁ (fun _ => rfl) g, uniformShift D v₁ (fun _ => rfl) g⟩,
      (Finite.injective_iff_bijective).mp cd,?_,?_⟩
    · have hC : H C = L (Fintype.card G) := le_antisymm
        (by simpa using h_cover C univ (fun _ => mem_univ _))
        (h_shift_lower C u₁ (fun _ => rfl))
      have hD : H D = L (Fintype.card G) := le_antisymm
        (by simpa using h_cover D univ (fun _ => mem_univ _))
        (h_shift_lower D v₁ (fun _ => rfl))
      unfold mi
      rw [hC,hD,h_inj _ cd,Fintype.card_prod,lm Fintype.card_pos Fintype.card_pos,sub_self]
    · intro x
      unfold A B C D
      abel
  · rw [j]
    exact add_pos_of_pos_of_nonneg (Real.log_pos (by exact_mod_cast hg))
      (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α:=G)))
  · unfold violation
    rw [j,h_inj _ cd,h_inj _ abc,h_inj _ abd,Fintype.card_prod,lm Fintype.card_pos Fintype.card_pos]
    linarith only [ha,hb,hAB,hAC,hAD,hBC,hBD,hcost]
end

noncomputable section
variable {n : ℕ} {I : Type} [DecidableEq I]
def price (T : Finset I) (U V P : I → W n) :=
    2 * L #(T.image U) + 2 * L #(T.image V) + L #(T.image P)
def Achieved (r : ℝ) : Prop :=
  ∃ (m : ℕ) (A B C D : W m × W m → W m),
    regular A B C D ∧ 0 < joint A B C D ∧
    r < (mi A B - cmi A B C - cmi A B D - mi C D) / joint A B C D

theorem finishMap (T : Finset I) (ht : 0 < #T) (U V D P : I → W n)
    (hd : ∀ i, D i = U i - V i) (hp : ∀ i, P i = U i + V i)
    (inj : Set.InjOn D ↑T)
    (size : L #T ≤ (2:ℝ)^114*L 2)
    (slack : price T U V P + 500*L 2 < (3-2*target)*L #T) : Achieved target := by
  let m := (Nat.log 101 (2*#T)).succ
  let d := T.image D
  have he : #d = #T := card_image_iff.mpr inj
  have hw : 2*#d ≤ cnt m ∧ cnt m ≤ 256*#T := by
    unfold cnt m
    rw [wcard,he]
    have h1 := Nat.lt_pow_succ_log_self (by decide : 1 < 101) (2*#T)
    have h2 := Nat.pow_log_le_self 101 (x := 2*#T) (by omega)
    rw [pow_succ] at h1 ⊢
    omega
  obtain ⟨f,S,hst,hs,hj⟩ := thin d m hw.1
  have sn : S.Nonempty := card_pos.mp (by omega)
  letI : Nonempty ↥S := sn.to_subtype
  have hpre (j : ↥S) : ∃ i ∈ T, D i = j.val := mem_image.mp (hst j.property)
  choose g hg eg using hpre
  let a := fun j => proj f (U (g j))
  let b := fun j => proj f (V (g j))
  let R := fun t => (T.image t).image (proj f)
  have mem (t : I → W n) (x : ↥S) : proj f (t (g x)) ∈ R t :=
    mem_image_of_mem _ (mem_image_of_mem _ (hg x))
  have add (x : ↥S) : a x + b x ∈ R P := by
    unfold a b
    rw [← projAdd,← hp]
    exact mem P x
  have sub (x : ↥S) : a x - b x = proj f x.val := by
    unfold a b
    rw [← projSub,← hd,eg]
  have hi : Function.Injective (fun i => a i - b i) := by
    intro x y heq
    change a x - b x = a y - b y at heq
    rw [sub x,sub y] at heq
    exact Subtype.ext (hj x.property y.property heq)
  have hc (t : I → W n) : L #(R t) ≤ L #(T.image t) :=
    ll (card_pos.mpr (((card_pos.mp ht).image _).image _)) card_image_le
  have h₁ := ll ht (show #T ≤ 2*#S by omega)
  rw [lm (by decide) (by omega)] at h₁
  have h₂ := ll (by unfold cnt; exact Fintype.card_pos) hw.2
  rw [lm (by decide) ht,show 256 = (2:ℕ)^8 from rfl,lp] at h₂
  push_cast at h₂
  have small : L (cnt m) < ((2^115:ℕ):ℝ)*L 2 := by
    push_cast
    linarith only [h₂,size,l2]
  have hlow : L #T ≤ L (cnt m) := ll ht (by omega)
  have hc' : 2*L #(R U) + 2*L #(R V) + L #(R P) + 372*L 2 < (3-2*target)*L (cnt m) := by
    unfold price target at slack
    unfold target
    linarith only [hc U,hc V,hc P,slack,l2,hlow]
  have hdense : cnt m ≤ 512 * Fintype.card ↥S := by rw [Fintype.card_coe];omega
  obtain ⟨U',P',a',b',ha',hb',hp',hi',cost'⟩ :=
    fill (R U) (R V) (R P) a b (mem U) (mem V) add hi hdense small hc'
  have inj' : Function.Injective (fun i => a' i - b' i) := by
    intro x y heq
    exact (hi' x).symm.trans (heq.trans (hi' y))
  obtain ⟨A,B,C,E,reg,hj0,hv0⟩ := liftAny target U' (R V) P' a' b' ha' hb' hp'
    inj' cost' (show 1 < cnt m by omega)
  refine ⟨m,A,B,C,E,reg,hj0,?_⟩
  rw [← sign_check]
  exact (lt_div_iff₀ hj0).mpr hv0

theorem bothMaps (T : Finset I) (ht : 0 < #T) (U V D P : I → W n)
    (hd : ∀ i, D i = U i - V i) (hp : ∀ i, P i = U i + V i)
    (hi : ∀ x y, D x = D y → U x = U y → x = y)
    (hi' : ∀ x y, D x = D y → V x = V y → x = y)
    (hi'' : ∀ x y, D x = D y → P x = P y → x = y)
    (size : L #T ≤ (2:ℝ)^114*L 2)
    (h : ∀ i ∈ T, price T U V P + (1-4*target)*L #(fiber T D i) + 1000*L 2 <
      (3-2*target)*L #T) : Achieved target := by
  obtain ⟨S,b,Q,sub,hs,inj,hb,⟨j,hj,eb⟩,hq,hQ,ha,hu,hv,hh⟩ :=
    firstMap T ht U V D P hp hi hi' hi''
  apply finishMap S hs U V D P hd hp inj ((ll hs (card_le_card sub)).trans size)
  have hq0 : 0 < Q := by omega
  have eq := ll hq0 (hQ.trans (Nat.mul_le_mul_right b (by decide : 808 ≤ 2^10)))
  rw [lm (by decide) hb,lp] at eq
  have ea := ll ht ha
  rw [lm (by decide) (by positivity),lm (by positivity) hs,lm hq0 hq0] at ea
  have hy (Y : I → W n) (hy0 : Q * #(S.image Y) ≤ 6472 * #(T.image Y)) :
      L Q + L #(S.image Y) ≤ 13*L 2 + L #(T.image Y) := by
    have ep := card_pos.mpr ((card_pos.mp hs).image Y)
    have ey := ll (Nat.mul_pos hq0 ep)
      (hy0.trans (Nat.mul_le_mul_right _ (by decide : 6472 ≤ 2^13)))
    rw [lm hq0 ep,lm (by decide) (card_pos.mpr ((card_pos.mp ht).image Y)),lp] at ey
    push_cast at ey
    exact ey
  have hj' := h j hj
  rw [← eb] at hj'
  push_cast at eq
  unfold price target at hj' ⊢
  linarith only [eq,ea,hy U hu,hy V hv,hy P hh,hj',l2]
end
end Advance

/-! ### FullBridge -/
namespace Advance
open Finset
open IngletonScore (L lm lp ll l2)
theorem overhead (n : ℕ) (hn : n=2^110) :
    (3-2*target)*10201*L (n+1)+1000*L 2 < (n:ℝ)*(eps*L 2) := by
  have e := ll (a := n+1) (b := 2^111) (by omega) (by rw [hn]; decide +kernel)
  rw [lp] at e
  subst n
  push_cast at e ⊢
  unfold eps target
  linarith only [e,l2]

theorem claim (n : ℕ) (hn : n=2^110) (w : Cell → ℕ) (m q r : F → ℕ) (t s : ℕ)
    (ht : 0 < t) (htot : ∑ i,w i = t) (hm : ∀ d,∑ i, w (d,i) = m d)
    (hq : ∑ i,q i ≤ s) (hr : ∑ i,r i ≤ s)
    (hc : ∀ a : Cell, 0 < w a → 0 < m (dx a) ∧ 0 < q (ux a) ∧ 0 < q (vx a) ∧ 0 < r (px a) ∧
      (2+2*target)*L (w a) + (1-4*target)*L (m (dx a)) + 5*L s + eps*L 2 ≤
      2*L (q (ux a)) + 2*L (q (vx a)) + L (r (px a)) + (3-2*target)*L t) : Achieved target := by
  obtain ⟨T,htT,hh⟩ := heavy n w t ht htot
  apply bothMaps T htT (applyTo ux) (applyTo vx) (applyTo dx) (applyTo px)
  · intro x
    funext j
    change (x j).1=(x j).2-((x j).2-(x j).1)
    abel
  · intro x; rfl
  · intro x y e f
    funext j
    exact Prod.ext (congrFun e j) (congrFun f j)
  · intro x y e f
    funext j
    have e₁ : (x j).1 = (y j).1 := congrFun e j
    have e₂ : (x j).2-(x j).1 = (y j).2-(y j).1 := congrFun f j
    rw [e₁] at e₂
    exact Prod.ext e₁ (by simpa using congrArg (· + (y j).1) e₂)
  · intro x y e f
    funext j
    have e₁ : (x j).1 = (y j).1 := congrFun e j
    have e₂ : (x j).2+((x j).2-(x j).1) = (y j).2+((y j).2-(y j).1) := congrFun f j
    rw [←add_sub_assoc, ←add_sub_assoc, e₁] at e₂
    apply Prod.ext e₁
    apply mulcancel5 2 _ _ (by decide)
    rw [mul_two,mul_two]
    simpa using congrArg (· + (y j).1) e₂
  · have sz : #T ≤ 10201^n := by
      have hh' := card_le_univ T
      rw [Fintype.card_fun,cc,Fintype.card_fin] at hh'
      exact hh'
    have hT := ll htT (sz.trans (Nat.pow_le_pow_left (by decide : 10201 ≤ 2^14) n))
    rw [lp,lp] at hT
    have e : (n:ℝ) = 2^110 := by rw [hn];norm_num
    rw [e] at hT
    push_cast at hT
    linarith only [hT,l2]
  · intro x hx
    obtain ⟨same,large,hpos⟩ := hh x hx
    have h0 := fun i => hc (x i) (hpos i)
    have hM := diffSize T x same w m hm hx hpos
    have hU := projSize T x same q ux s hq hx (fun i => (h0 i).2.1)
    have hV := projSize T x same q vx s hq hx (fun i => (h0 i).2.2.1)
    have hP := projSize T x same r px s hr hx (fun i => (h0 i).2.2.2.1)
    have hW : 0 < mass w x := prod_pos fun i _ => hpos i
    have hL := ll (by positivity) large
    rw [lp, lm (Nat.pow_pos (Nat.succ_pos n)) (Nat.mul_pos htT hW), lp, lm htT hW] at hL
    push_cast at hL
    have add := sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ => (h0 i).2.2.2.2)
    simp only [sum_add_distrib, ← mul_sum, sum_const,card_univ, Fintype.card_fin,nsmul_eq_mul] at add
    rw [logMass w x hpos] at hL hM
    rw [logMass _ x (fun i => (h0 i).1)] at hM
    rw [logMass _ x (fun i => (h0 i).2.1)] at hU
    rw [logMass _ x (fun i => (h0 i).2.2.1)] at hV
    rw [logMass _ x (fun i => (h0 i).2.2.2.1)] at hP
    simp only [Function.comp_apply] at hU hV hP hM
    have hs := overhead n hn
    unfold price fiber
    unfold target at hs add ⊢
    linarith only [add,hL,hU,hV,hP,hM,hs]
end Advance

/-! ### Numbers -/
namespace Advance
open Finset
def c0 : Dn := lower 99999999999999999999999999999999999999998460 176702444371752999151881785 [(37274, 25582419768300296421947711007313404263186345, 680956089269843456577081), (36770, 36317366705986432569052534562715651617827765, 2669309679543243656761), (36900, 24123144307924510425673356380125517833439622, 10384459543702818361), (36749, 22478718385354594678554353231661459167491639, 40535624562921017), (36722, 42659437807628194962379477607609870928299722, 159358567730745), (36959, 32829401027326363998863035707615545066237855, 620871437881), (36862, 39410991663394591054198008595708242757413410, 2429701689), (36930, 27561636270423357130106616342808900051666080, 9457209), (36798, 26079472536603553167791519208397573146292519, 36921), (36777, 39114983093613975775497152769102160574232058, 144)] (by decide +kernel)
def c1 : Up := upper 100000000000000000000000000000000000000000101 176702444371752999151881786 [(37274, 25582419768300296421947711007313404263293817, 680956089269843456577082), (36770, 36317366705986432569052534562715651656885588, 2669309679543243656762), (36900, 24123144307924510425673356380125524474960802, 10384459543702818362), (36749, 22478718385354594678554353231663043495715257, 40535624562921018), (36722, 42659437807628194962379477608379583722503422, 159358567730746), (36959, 32829401027326363998863035859256497025014378, 620871437882), (36862, 39410991663394591054198055198385941827157051, 2429701690), (36930, 27561636270423357130114959654545701897029521, 9457210), (36798, 26079472536603553169812546798898872261991572, 36922), (36777, 39114983093613976551487914865518082306983428, 145)] (by decide +kernel)
def c2 : Dn := lower 1 0 [(0, 1, 0), (0, 1, 0), (0, 1, 0), (0, 1, 0), (0, 1, 0), (0, 1, 0), (0, 1, 0), (0, 1, 0), (0, 1, 0), (0, 1, 0)] (by decide +kernel)
def c3 : Dn := lower 4 2417851639229258349412352 [(368, 22300745198530623141535718272648361505980416, 680020773533228910772224), (36720, 22300745198530623141535718272648361505980416, 2656331146614175432704), (36720, 22300745198530623141535718272648361505980416, 10376293541461622784), (36720, 22300745198530623141535718272648361505980416, 40532396646334464), (36720, 22300745198530623141535718272648361505980416, 158329674399744), (36720, 22300745198530623141535718272648361505980416, 618475290624), (36720, 22300745198530623141535718272648361505980416, 2415919104), (36720, 22300745198530623141535718272648361505980416, 9437184), (36720, 22300745198530623141535718272648361505980416, 36864), (36720, 22300745198530623141535718272648361505980416, 144)] (by decide +kernel)
def c4 : Dn := lower 368 10304354123762296147940026 [(2038, 22798717498849892731508211972002910678083250, 680171231673959202427578), (36728, 24853414523849844369486390148560989218659169, 2659215334754790675130), (36760, 22708665596968231454596474317650297788463088, 10378177920559747770), (36726, 36093806951203393001875327573730976959324760, 40727925884195514), (36897, 39720885798966581881888618359927673027039042, 159245354144442), (36933, 25586738459597404227404169192811280555298321, 619327001274), (36770, 37921149552559890218126358820275384550425665, 2428768954), (36916, 23460787280263358898154416601570489086740834, 9441978), (36738, 36959001439248005684244101893078058120025390, 37050), (36906, 33370185891224692440764466908604760927402516, 144)] (by decide +kernel)
def c5 : Dn := lower 33101 18151522115025298067200522 [(3699, 37099776103056878011550277217855167072219826, 683488494890480421739018), (36907, 44157037204844404429341874596048744037726631, 2674511362082000247306), (36972, 27477761578837511012218842828557450374623101, 10397995311728597514), (36797, 23904264248202492225126058211900818716917580, 40560593706588682), (36745, 34874410405523644855529748451698867440398181, 159038943959562), (36885, 24567993854196193057146629600074929005168168, 619075246602), (36755, 37770369865767259477401434601826044363948970, 2428672522), (36914, 33842068751610605919837022618686434179401932, 9476618), (36874, 22956578579489432837193355974374417380529162, 36874), (36730, 36349018626461142942430074311750239406865925, 144)] (by decide +kernel)
def c6 : Dn := lower 2666276 25806207706455198675091473 [(5320, 35655748344995125369386815287100780563856140, 683218017588686138228753), (36893, 27895636393489234551043377032278180755778088, 2662288477319650459665), (36802, 35594722438337333914698458067407279150664600, 10424901535826558993), (36892, 35984569509486134323864723383570304398928466, 40726695017037841), (36896, 36564170613204182351505578955609021887499870, 159113998614545), (36902, 34148061565628006944082856376734355631581315, 621115457553), (36877, 28744858098603907666577209427946980980519489, 2422063121), (36813, 37512231530370076567295632454067546314300043, 9486353), (36912, 23391739453521959296761774882964692001876391, 36881), (36737, 34757928874696496506757479033221272657632876, 144)] (by decide +kernel)
def c7 : Dn := lower 192185393 33267128158130059398874400 [(6900, 33530977390697390145198410201087359212001015, 682799426329507424372000), (36870, 34537456387156050285743056625601762757059177, 2667972331836256290080), (36881, 32738546312611495082441456114426099193973933, 10416206123436082464), (36861, 38773416331170046432168199549249488607743497, 40757006904591648), (36924, 27112004259672553198573619574759510166381831, 158639560590624), (36792, 24761405419491993082854758133102279686279986, 619123836192), (36758, 35147453377950556221823660538538702285103130, 2426930464), (36888, 22612522361799637687557363257190798247185217, 9438496), (36725, 24364395080040974545785842152123074480068606, 36896), (36752, 35895619253989908605544498289102687692452805, 144)] (by decide +kernel)
def c8 : Dn := lower 12395975673 40534258502687783885547300 [(8439, 30741828856177613938463691417759976580889997, 682207753750847927166756), (36838, 32796163910876540646632052935980872958760592, 2666595563535464736548), (36862, 30408864054424490492936961023429351523012687, 10408532109365159716), (36834, 32299080528055916168404842988117229925045777, 40682817204856612), (36856, 39008619246304066788872273449831915504785927, 159216651544356), (36926, 31877785393635286150589139286107148147072817, 620689172260), (36851, 43310608232214781324926635638963723773037111, 2431985444), (36965, 24794004384288989517777347373089579865792180, 9447204), (36759, 24611486523490806445368374361828623134156860, 36900), (36756, 29700781302022296635858491117364412184320518, 144)] (by decide +kernel)
def c9 : Dn := lower 715461245222 47607598712982067170278899 [(9937, 27477567813496314692128473841633962462210444, 681442972706402681781747), (36797, 23861150113024188972114723529902063159489732, 2658131026112310967795), (36744, 43937039837782982998424531291421092258072670, 10446790782686887411), (36970, 30601558692052851862672604564978170948934277, 40660893693935091), (36836, 40684405403447710931990088339526927649404676, 159283373178355), (36942, 23091988243340726387148278389971755320770608, 618691329523), (36732, 40954267845555531974285544296687437415532285, 2430631411), (36944, 31363661775406464135505848153328197164915962, 9469427), (36845, 43157947237743717650126820950248025582222573, 37107), (36963, 40163345985278987584414243392230689343354704, 144)] (by decide +kernel)
def c10 : Dn := lower 36951882686929 54487148780646718689028197 [(11394, 23943709967197904827619855813169029710977073, 680505074829981124175973), (36746, 26594314009608299514222063609935641400835663, 2661017097449940494437), (36785, 22779298140537388212286661671840640525165840, 10378500764761368677), (36727, 39964646522781684071507172270255469277498275, 40769295109105765), (36935, 30630919353386577219371713956444846666174534, 158833137199205), (36837, 26002666482304806204964931037615001652305013, 619426916453), (36776, 36766998979473104761341413919769071382368503, 2428020837), (36904, 35183162569282536166074053669738280150997306, 9480293), (36888, 29325671111644271881700354626513169934119950, 36965), (36821, 24547503098935907646115382616753964831562095, 144)] (by decide +kernel)
def c11 : Dn := lower 1707780634069300 61172908705562520271112143 [(12809, 40681705639935474068143013547671672074591753, 684116426485234728880079), (36942, 22703006073528493952843332556676324601023433, 2656806914256473081807), (36726, 33862636536238129637213242406830290807207876, 10419715619531704271), (36874, 26819877381555051624998731766433132748275006, 40607328302974927), (36788, 24743277787056084487492600259437164689520705, 158494540351439), (36758, 29138721317663904391927792050809757290651463, 620132485071), (36818, 38200148840122359168576131791432199295232688, 2428946383), (36918, 38306650048847456085722895667207122583222604, 9488335), (36919, 39064176758746109203262613418467219849962081, 37071), (36927, 22945169580116375951383777091739731196903507, 144)] (by decide +kernel)
def c12 : Dn := lower 70627308450311785 67664878487727165395723245 [(14184, 33693135339496364855921596557168414032649914, 682832294704117684659181), (36872, 29689648088842333645864354741441239682259683, 2663947218299097474029), (36825, 36082985010403872533802795544724878267328584, 10426317852401230829), (36897, 36785715877621707233396104320502198511858598, 40735636708156397), (36904, 40079133963930938429486235914827520502835500, 159259596710893), (36936, 31854609965411325399562004485286040975947932, 620684665837), (36851, 35953113190189433220803795486979557175815611, 2427479021), (36896, 29229709629454120601616430343546171534700113, 9462765), (36819, 42428914301701757747069782993141997143389772, 37101), (36957, 32802087696041408777013722049400880184252138, 144)] (by decide +kernel)
def c13 : Dn := lower 2613715329679940927 73963058127140627475178606 [(15518, 27204970483233253281289397636466752435862632, 681375045969473049044078), (36793, 29738828067015422371562364540659974599289590, 2663991265477516436590), (36826, 27560385883848876880271561329518219830680140, 10398307436782265454), (36798, 25778332585453291915986386695468227276335797, 40591243783545966), (36773, 32003982197470540569044814892858916585492832, 158902695339118), (36853, 29771379274823285384479256242816763208722221, 620265579630), (36826, 36468028390122790914700089566622166543997945, 2427823214), (36901, 34807654904086022969533567064467009496258617, 9479278), (36884, 30087053248251214256330526426601843090504018, 36974), (36830, 33919644027744652668333174181280334912208845, 144)] (by decide +kernel)
def c14 : Dn := lower 86554364433713726330 80067447623802906106561113 [(16810, 42830155039949881768713648958911109455216291, 684467046764170064331353), (36961, 22816013529226272241545678103974868092040922, 2656939055791327052377), (36728, 30178612690822706935709986002361714920088940, 10407741966309818969), (36831, 36918426232864484579391798777038224587115454, 40737099079647833), (36906, 25190337621486785139724614050567878672136925, 158522944946777), (36764, 44580036106228972806906147199487582299344149, 622767276633), (36975, 39432725138863770180260773732545523056603955, 2429715033), (36930, 31739404400319137716889917959288894237291350, 9470553), (36850, 28441049991152995266632656166797589640277588, 36953), (36809, 39533911448068495597018222166826470628075284, 144)] (by decide +kernel)
def c15 : Dn := lower 2564866208902139782114 85978046977714001289664024 [(18062, 32868932345177348973186028685020163697219512, 682663564122469439886872), (36863, 26815308177815318988551314317047872203201826, 2661237333314238666264), (36788, 23687236404817264133553344808060805819302280, 10382563846945756696), (36742, 27013713627939694864901228723129615183129837, 40610252642833944), (36790, 39087525013227769903526419813696806225012021, 159219856954904), (36927, 26737585806259124856634147089823717110764318, 619599615512), (36787, 22533595132278055511345164350769094519391946, 2416170520), (36723, 39817491132326042180004495528318660164631498, 9491992), (36934, 23826294286323184427999114362380912826212341, 36888), (36744, 30220645090257765999632897974391031444966804, 144)] (by decide +kernel)
def c16 : Dn := lower 68011995550165875372210 91694856188873913024143162 [(19273, 24591561583567336632063710052059447913400840, 680686964527240820580154), (36756, 24139203436418920726530095509890737136972132, 2658439353972541382458), (36749, 26653893542552963135743662947837324887720205, 10394830672727662394), (36785, 40395980108838780544748444764334390523406066, 40773654426181434), (36939, 29892104110770113396395157181119018658548833, 158794407763770), (36828, 25690949187283746192935437974216769001118879, 619352186682), (36772, 26836006401527229652910777197219197441391079, 2420399930), (36788, 28860146720548101475720790198082987466357368, 9461562), (36815, 26129704647977861856240655300726083310061435, 36922), (36778, 32007494008594228183357579840215811694547544, 144)] (by decide +kernel)
def c17 : Dn := lower 1613806190581444307723083 97217875257282641309996511 [(20442, 35874113074929470481175736946717346955515188, 683259614461353851622879), (36895, 33288190512517917911556212099276914076029407, 2666991861839944750559), (36867, 42996991042508387514057808870175045867639646, 10444542443655534047), (36962, 30863470708113150920857717903496924329136886, 40664354476266975), (36840, 22532995266441796861557893947735241190071970, 158346108999135), (36723, 39547055290516435266141292933090824468474925, 622024988127), (36931, 33300657576696061936180643751007765983766348, 2425624031), (36868, 23661326097135880369038129312767006522507962, 9442783), (36741, 40825737508409680839893572353675066209535444, 37087), (36943, 28053312443449953152773644825245951690071742, 144)] (by decide +kernel)
def c18 : Dn := lower 34265911905563049317672978 102547104182940186147223439 [(21571, 25510020127764613401532034745760136974942473, 680936780959069242587023), (36769, 35160460733161436631673962440276829338558943, 2668448112842739218319), (36888, 24859169757574185708192580567587937393754749, 10387583971653515151), (36760, 24095399183751244029353615331206885216798735, 40563827769800591), (36748, 33485399563281770004057128590787252920824516, 158974472288143), (36870, 24381709837844802995672739667245541345607047, 619028084623), (36752, 43055033829059963701788847632372651647146050, 2431842191), (36962, 43594086002532649375011828773324337240843492, 9500559), (36967, 32931378385207415920550119369967602749552202, 37007), (36863, 43591975879394731677000628178411553009358895, 144)] (by decide +kernel)
def c19 : Dn := lower 651055884397379036443766077 107682542965846547535823935 [(22658, 35369993883393245122510720614248192307485585, 683163196986126283899967), (36890, 28445661771695787834691883328848149341295237, 2662808106980924785727), (36809, 41209402021578202959096476285931229321391473, 10440128038835389503), (36946, 38444678616039310244916952373480745116563898, 40753549283492927), (36921, 24524839562102536865763958811614867983236707, 158480474375231), (36755, 24081867516168436339959463016352059379698159, 618951410751), (36748, 29000202270332507408033655351068813444507987, 2422277183), (36817, 22558621472725899259367250594194234640143168, 9438271), (36724, 26451714044756720568851186277186873362459807, 36927), (36783, 23006321787465220829786933507517819531781308, 144)] (by decide +kernel)
def c20 : Dn := lower 11069278149757469859032101367 112624191606001725475797996 [(23705, 23905274318090887797635811735975234675285978, 680494129576785685134316), (36745, 35253694566139946073362827141277661591815685, 2668518588328211004396), (36889, 24483705963281854470432232419650411714907043, 10386001863087373292), (36754, 31339430379254109937361792008018439067186637, 40670569063922668), (36845, 35410412439211630255268306832554749781392569, 159063138515948), (36890, 38105894792117213885084440809041703284819730, 621794966508), (36917, 40704654576438461724956166038218995079175065, 2430483436), (36942, 26229078357351651442328162622043857905294497, 9452524), (36779, 42290740583079610173221830044745296767452785, 37100), (36956, 28462601835664831600531383664595928170278697, 144)] (by decide +kernel)
def c21 : Dn := lower 168409036117896409598339487184 117372050103405719967145623 [(24710, 31502646037676614070394035028060827796928533, 682374311696786736717463), (36847, 33464962964717390434038667736035907114962586, 2667132812810888322711), (36869, 41707977898940002125056537934367257522096338, 10441378226523250327), (36951, 26105301458336784470050964478778437189245297, 40596362087800471), (36778, 25198223567754557384809256214774776330852264, 158523441454743), (36765, 24149612740022421306902032197116371459995742, 618968817303), (36749, 29764122493047392839781488133800234735615840, 2422906519), (36826, 34261705286278485214556909452852824403632738, 9477783), (36878, 33644766005376373275202872124872583767939745, 37015), (36871, 41106736062314811908837125093909908531179550, 144)] (by decide +kernel)
def c22 : Dn := lower 2292749130355623030110466871440 121926118458058531009866817 [(25674, 40472953174067048009138211865030732004675552, 684081376863259793435713), (36940, 24331740465714369777727863779028062433699340, 2658650780428956740673), (36752, 25464330612085018664578364758269107042715408, 10390084347029236801), (36768, 44440513954304007220640804074994072137488153, 40812403331836993), (36974, 35349476388823001712006008251699424839230162, 159060406447169), (36890, 24519080219814359811886323027133508986300978, 619062897729), (36755, 22676605842962332787433854471017244066838487, 2416323649), (36726, 25139717599014654010300849102036784311929726, 9448513), (36764, 26637930839802768491716991140003314444362419, 36929), (36785, 34652468593097405074190553753945994733533976, 144)] (by decide +kernel)
def c23 : Dn := lower 27931402433965518329721336940732 126286396669960158603961577 [(26598, 25346460391652399228310776189506932731121562, 680892958593335210075369), (36767, 27100862533723090093599218267557094449408048, 2661519235256125809897), (36791, 44576557951934095072180737727627007512927793, 10448293006719116521), (36975, 38652909312592418737672853342891519332524820, 40755742842610921), (36923, 24440504989520849350527443972486002079325792, 158475010237673), (36753, 39881747091609743545252593198381710548183194, 622077207785), (36934, 36002194499803311924214889727529585709860079, 2427512041), (36896, 41447398927755835450512030225772426745436382, 9495785), (36948, 41978236051717395109096723795819682051914446, 37097), (36953, 34100572942712548468627869667395068829391997, 144)] (by decide +kernel)
def c24 : Dn := lower 304490680278819778095620463893142 130452884739110602749429903 [(27480, 30950259774364463622567450570676216717410734, 682253789852752277063823), (36841, 23120124409115064717260872255508149454756047, 2657291433218685978767), (36733, 27967390550987694464298843880918667248944198, 10399831423479105679), (36803, 34353267650069652239243796332615970350746113, 40707855596832911), (36879, 33312826707405753680068504527968432563623118, 158966276081807), (36868, 25981258338942912531106642335511931486917576, 619421812879), (36776, 29777337221114537845153417918437109274913836, 2422917263), (36826, 38384831869596452958399189155653267345945922, 9488527), (36920, 32917634027867530806642079511135598108351278, 37007), (36863, 39173704557478365648211046992058887959083845, 144)] (by decide +kernel)
def c25 : Dn := lower 2970300062450725265354624866144619 134425582665509863446271796 [(28321, 36844768924705980317789243505814889327937531, 683441504158641349187380), (36905, 30215120546484075022667545569251978634647113, 2664414118390346798900), (36832, 25155242301811400832937566784298461316788910, 10388814785385060148), (36764, 31198712254951330523933308330330888248557413, 40668741594502964), (36844, 22378291446087688227370899949993977928886140, 158335180724020), (36721, 27115785157361158191794521821859148053216458, 619686647604), (36792, 25661302914949845452652875824580379847478919, 2419316532), (36771, 39937187297515721747508680269016907306937380, 9492276), (36935, 25688796840297412979674726706514500365392893, 36916), (36772, 26266551816221796426345576877719824428574163, 144)] (by decide +kernel)
def c26 : Dn := lower 25928160226898931089486501898688286 138204490449157940694487254 [(29121, 42761401918215954041481405650518753728383138, 684456101511002426446038), (36960, 30245140849503169162157871884677372459145787, 2664440546697398718678), (36832, 32436665631330886480340180178047894821344788, 10415243092436979926), (36858, 28952630950908022809181811647740527448166756, 40638400835621078), (36816, 29635788477336794497003959877700187670301289, 158780747419862), (36825, 22668886525964331261518444828627257397333175, 618576744662), (36726, 23041327980101519026569481726941531963799763, 2416709846), (36732, 23341071157676599005802049914184689773826937, 9441494), (36736, 39902456778162341875570913753614528021606839, 37078), (36934, 41119414592480964959641526466143547668349281, 144)] (by decide +kernel)
def c27 : Dn := lower 202529428327442849566543591356060848 141789608090054834494076279 [(29881, 24191488780673241538790533199102871504001154, 680575215426965863626103), (36750, 23189106060129097532289116988581677576960314, 2657370718139841738103), (36734, 29980926427979335302361844035545092834257543, 10407058750596937079), (36829, 27455044431168230049324688615493435485800497, 40616833320187255), (36796, 38685674399749301270349480150935773242978893, 159203464541559), (36923, 30360868421627278968367375777253765051577338, 620387071351), (36833, 43112406234862680490648178236552840622139786, 2431874423), (36963, 30651346432564454112543526140921889262640631, 9467255), (36837, 30841552847237670590425374093740728494006301, 36983), (36839, 37572165679309540536919313619322014231609373, 144)] (by decide +kernel)
def c28 : Dn := lower 1415629582151631015879335222347042910 145180935588200544845038870 [(30599, 26685037198214375847901619556841780682695154, 681243578872270951154966), (36786, 27235760948569867796034485849396881514615585, 2661651376791385408790), (36793, 39726932701499516730949493033661228724017554, 10436319353902859542), (36933, 26603514741141908780654765256610353041257929, 40604039048201494), (36785, 24888457850621951706630788689430783603572301, 158503820461334), (36760, 32571982443741804748701682824331618888001723, 620822660374), (36859, 42024541388519555849639477837607498395052527, 2431255830), (36954, 22610168866918373232604127329396684512890894, 9438486), (36725, 23723762147453400862287345582910216403102331, 36886), (36742, 40076609824731092802493710895953027366266098, 144)] (by decide +kernel)
def c29 : Dn := lower 8854339695073033770778416016936828083 148378472943595071747375028 [(31276, 28697072038879121984446264013547259880085255, 681738825364048043818932), (36813, 24501469700247602768494992730392693561713684, 2658835778578320179124), (36754, 37733419711539672748223949021885061402385686, 10430967308316819380), (36914, 26341386734557545075634408594421715287955539, 40600018019663796), (36781, 31566026990461338854636518153206704401961880, 158880838434740), (36848, 27991114813640427697285449867397066013336617, 619883511732), (36803, 42681498753703816599558506757173252977003813, 2431631284), (36959, 37475162241281601795470645383252583401069276, 9486260), (36911, 36322154895848727484740209262681695935585019, 37044), (36900, 24951184663288644177583927356732947694869320, 144)] (by decide +kernel)
def c30 : Dn := lower 49557317157809923596941321120213738901 151382220156238415201084751 [(31912, 30086517588893496841162900935892829259909392, 682060954902297141617999), (36830, 33765397702411337514353486900244814000204500, 2667370667574355600719), (36873, 25690256686793377913278321498715986463004443, 10391002613838816591), (36772, 26651459796706632559421673906892015838137787, 40604770234574159), (36785, 39462626279648862125016173525775124628359491, 159235006833999), (36930, 38536493605569345177626869442863512640503677, 621864592719), (36922, 22583034741506258812149240333883201242760262, 2416223567), (36724, 34890622074977439960436992591776915236513160, 9479503), (36885, 27671989221681263631179562349176138464488522, 36943), (36799, 36268266818611826689627301058275624854000639, 144)] (by decide +kernel)
def c31 : Dn := lower 248201529021000192749616807755157284403 154192177226130575206168041 [(32507, 30751819463618102801852184043779841197090835, 682209967487018244552169), (36838, 35640904601858721053674953586566299021441599, 2668809299705782121961), (36893, 25075053145743750472701165363734664003933597, 10388482864506779113), (36763, 27554092981468358969189797984534141265045486, 40618295692932585), (36798, 24314546577792187749161254385752284392246399, 158466814031337), (36751, 42498166908218900058111040923607176247850871, 622470936041), (36958, 24899515602292020701583252819633971834623757, 2418587113), (36760, 36494664416930600163035840413045870542355036, 9483753), (36901, 41961390731725564472698787588626587642725794, 37097), (36953, 30770735709984384202416979264236102109512823, 144)] (by decide +kernel)
def c32 : Dn := lower 1112362079854612570191894244185490595677 156808344153271551762624897 [(33061, 30643210840940345686752700087662317994566490, 682185863118211352621441), (36837, 28815269303773824890014724483072956643545782, 2663151674972599742849), (36814, 35087014961425925615369176584207145925172131, 10423408060320706945), (36887, 29109449182376796472748483019182732212968223, 40640594394739073), (36818, 29533878674908582630601940553342052362810034, 158775283282305), (36823, 37541722985973967951152776352533271780844745, 621702541697), (36912, 28604571917921345829336835399519087280569810, 2421944705), (36811, 42885009158220588572754091619887918151504120, 9499009), (36961, 31662127701110223493126947298660158495996638, 36993), (36849, 30475749846007975494757595261530983703788818, 144)] (by decide +kernel)
def c33 : Dn := lower 4461007525496178392469149614689529106410 159230720937661344870455319 [(33574, 29768865341552739668783029386764354037873348, 681988641795876465825815), (36826, 35688127222979424271365694576150828410771899, 2668844537448518014999), (36893, 35192662739701002166623933510413780581755484, 10423720607242672151), (36888, 31424227198482046912388562404643316480252135, 40671666339993623), (36846, 35360542787266063215276991363321775775568526, 159060902959127), (36890, 26564656525400622043001919518989255934091512, 619559409687), (36784, 34238597429505479630922551447360559040798411, 2426296343), (36878, 28307864949197198011336220872930185971727661, 9459735), (36808, 23776123237399390858977357568895943666790715, 36887), (36743, 35235169262556791371074772035748436285230043, 144)] (by decide +kernel)
def c34 : Dn := lower 16009021720694010441572365485440445104336 161459307579299954529659308 [(34046, 28193880390387199266390080935422960831627877, 681618303520013584165292), (36806, 33854932292806237244590482682887005304319048, 2667441143059827386796), (36874, 25302240459942983245318247122271090806941321, 10389420505272674732), (36766, 34663944034910340274470952916714518087764429, 40711511528696236), (36882, 41731258719371561781579336433071256948877325, 159323673061804), (36951, 30114122035711328095336784665287495346364720, 620336507308), (36830, 42700448561474094450366806909721385602714099, 2431642028), (36959, 41985003079855478814893773925193061151164933, 9497004), (36953, 35537159390563243587837157541197669850796607, 37036), (36892, 23777915011485140867576054729177360691733579, 144)] (by decide +kernel)
def c35 : Dn := lower 51409299876370206509906190436475433378392 163494104078187380740236862 [(34477, 26032266616294076379693784608465509666885560, 681074848290622707639870), (36777, 24598988883526393075131850681673722891622893, 2658941491806527858238), (36756, 26079362510577735175561670012338728115780361, 10392565348448642622), (36777, 39072760379580284419420146296410410146831564, 40760129960846910), (36927, 24272704861376586159996713989543046664427251, 158464081962558), (36751, 27345269525943299605651719116032263258311327, 619738867262), (36795, 27743092620243555433771306183548427758846889, 2421204542), (36800, 34978947605698425339577391854326922794512011, 9479742), (36886, 26430483384464167052370693463395338516721913, 36926), (36782, 37463350580968130262217441197608223242733792, 144)] (by decide +kernel)
def c36 : Dn := lower 147728280397933572520078423204033708105625 165335110434323623502187983 [(34867, 23433311914965967493329489424136662992003277, 680358276107703836249551), (36738, 27380392788759163692630991326362721473595859, 2661792327762328980943), (36795, 38535953119805929016499644212160841266796344, 10433155136770575823), (36922, 22502095721407427787690549558801193500126566, 40536046659734991), (36723, 27832292944680147309984753052862415928507528, 158681152916943), (36801, 39780497255333253065202632291166187334393132, 622061456847), (36933, 37561528826851201621722609309923358123137607, 2428538319), (36912, 32739704807412899427094875150904387095256678, 9473487), (36861, 39126249665778704077414403609624949753317239, 37071), (36927, 34452037302802557454039839418077122938216125, 144)] (by decide +kernel)
def c37 : Dn := lower 379866200793247997129242752897520206315005 166982326647708682815512670 [(35215, 41129167406011694323871339299519644619870448, 684190953454126615208030), (36946, 23343136382269047910782355628378959523727250, 2657546906853521203294), (36736, 40816558551743908892095001248730374900268847, 10439132276200546398), (36943, 26484061494898065259440541298549101574849134, 40602211578781790), (36783, 31457479597619014104795816605472372118319042, 158875374297182), (36847, 23177906801877621656762146776463042232668566, 618714341470), (36734, 26493394862469466640067023207397431997916061, 2420088926), (36783, 34426926362259107559648706105165630718455179, 9478238), (36880, 28821200486115275991695063588320099554061189, 36958), (36814, 36985257193596490783099052456013915999255279, 144)] (by decide +kernel)
def c38 : Dn := lower 874062969790316529507876642778552720675355 168435752718342558680210924 [(35523, 35188497721305682095560341523009036110281873, 683128147364151754087916), (36888, 30486379529359527740866302603303657316836160, 2664651973153814076908), (36835, 30989017655945489039677729062674319016311097, 10410496766738554348), (36841, 31851431660304209682997436876681152667672104, 40677149741276652), (36851, 35046365460623458830430809455123361520842797, 159046746103276), (36886, 43269732420797021957859669396399692671629051, 622582423020), (36964, 38940176743061839723991021718140820195143330, 2429410796), (36925, 40670284714050546477261738715276227732922347, 9493996), (36941, 42256802455297887542764574683665649246682966, 37100), (36956, 23174897595840410439258573424307326486594728, 144)] (by decide +kernel)
def c39 : Dn := lower 1799698883772935065018806680357119391327152 169695388646225251096282743 [(35790, 29350539840443083856149262916361740264308043, 681892224320648898102903), (36821, 30496472791705791983210259715735557505163338, 2664660782589498050167), (36835, 33729536692843603036382152956198044725455788, 10419306202422527607), (36872, 39143177603984434878486850663746021377836582, 40760861147219575), (36927, 38486301019120143651981608446832540889891074, 159195268335223), (36921, 32352676293166601817508387925774034649287362, 620780799607), (36857, 29817016618339226629678038786594448213024783, 2422949495), (36827, 26988680373734838692602138127755652041725435, 9455223), (36790, 30829176535865249356562510967532516262142013, 36983), (36839, 33903336652779361984800412816178338506990812, 144)] (by decide +kernel)
def c40 : Dn := lower 3315904626424956090386652077667751259277618 170761234431356760063728129 [(36016, 23866900367920929188435382837458381998551094, 680483184323618047252993), (36745, 23366329009501286482321126078320687579608751, 2657573335160573123073), (36737, 26315649161312591579616981537731892831021654, 10393502989214538241), (36781, 24577400896450342689551208379969153551956348, 40571870819899905), (36755, 41659445433139160392449028332714605029726117, 159320940993025), (36950, 38753614262097433668280952715834962387441782, 621899405825), (36924, 23788464769528973987706403810973417590975304, 2417482241), (36743, 40241258452949170225574820277595197766678152, 9492993), (36938, 22384012646491984201878623009543820179194777, 36865), (36721, 28949595958821761527728963824086722259551439, 144)] (by decide +kernel)
def c41 : Dn := lower 5467002489199787326262287993766497372985362 171633290073737085582547081 [(36200, 37841688079633406718751953007806776349345273, 683623393855928846751881), (36915, 27425747557388283146965026480216561552659001, 2661836374940748847241), (36796, 29433976653726596927625747934440648984414945, 10405144721152514185), (36822, 31537595222930699694320585527464658472193405, 40673128712738953), (36847, 44449299538258326281270446952880837515133991, 159423764076681), (36974, 37184351619922229769522517081662922066190738, 621643274377), (36908, 39548917137785574758801682434766230017427101, 2429786249), (36931, 33704425805685905720250269724577443525992789, 9476233), (36872, 32348539718211776883555863616636507361269492, 37001), (36857, 28856789633428968410497931196753655479660785, 144)] (by decide +kernel)
def c42 : Dn := lower 8065690817304778326594339764518688494289066 172311555573366227652739599 [(36344, 29246880227369116190516507064270591443035115, 681868119951842006172175), (36820, 24656054219857955663840802045312891642032149, 2659003157856315671055), (36757, 23598529416968567709587137625625275888237404, 10382173804198527503), (36740, 41352707202747263885665256602297133020836765, 40783159849026063), (36948, 23373862665053140837796775088780104147867222, 158404225958415), (36737, 28579472942350740589321593788169035124237961, 620012405263), (36811, 34253798742921324835286938947675237016359952, 2426307087), (36878, 31714493707166722218493282917669963357963812, 9470479), (36850, 23262272946082973942743470369969581038146692, 36879), (36735, 33578319885274693537879628423816899450814007, 144)] (by decide +kernel)
def c43 : Dn := lower 10648266850745073669666091281481663321090713 172796030930244186274305684 [(36446, 44074068917032253205126579170299123006287228, 684662095577096815941268), (36971, 33955942524550723657104410571831995272355884, 2667520427980983146132), (36875, 27123896607715605275673298321229881932199081, 10396647832390506132), (36792, 27703336210465636009159650796166480301882216, 40620489252050580), (36800, 24230935148328474987485278076957798298748683, 158461349893780), (36750, 35190400897120581243493017757958015259209337, 621301765780), (36888, 30911412110545750128655231735148022659061568, 2423821972), (36840, 33526182392694566434710680154689547097096448, 9475732), (36870, 33295867451231606929938271749368138291790763, 37012), (36868, 22805802402331369124690065460375529800836391, 144)] (by decide +kernel)
