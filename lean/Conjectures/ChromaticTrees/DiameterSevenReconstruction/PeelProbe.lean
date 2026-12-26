import Conjectures.ChromaticTrees.DiameterSevenReconstruction.RowRecGroups
import Conjectures.ChromaticTrees.DiameterSevenReconstruction.SeriesJoin

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.ZeroBasic
/-!
# Weighted forest polynomials

The coefficient ring is ℚ[Y] and the outer indeterminate is g. All products
are multiset products, so repeated weights retain their multiplicities.
-/

noncomputable section
open Polynomial
namespace D7.Zero

abbrev R := Polynomial ℚ
abbrev B := Polynomial R
abbrev Weights := Multiset ℕ

def Positive (M : Weights) := ∀ p ∈ M, 0 < p

def factor (p : ℕ) : B := 1 + X * C (X^p : R)

def P (M : Weights) : B := (M.map factor).prod

def Q (M : Weights) : R := (M.map fun p => 1 - (X : R)^p).prod

def head (d : ℕ) (M : Weights) : R := X^d * Q M

def star (d : ℕ) (M : Weights) : B := P M + X * C (head d M)

def double (a b : ℕ) (M N : Weights) : B :=
  P M * P N + X * (C (head a M) * P N + C (head b N) * P M - C (head a M * head b N))

lemma power_inj {a b : ℕ} (h : (X : R)^a = X^b) : a = b := by
  simpa only [natDegree_X_pow] using congrArg natDegree h

@[simp] lemma P_zero : P 0 = 1 := by simp [P]

@[simp] lemma P_cons (p : ℕ) (M : Weights) : P (p ::ₘ M) = factor p * P M := by
  simp [P]

lemma P_add (M N : Weights) : P (M+N) = P M * P N := by simp [P]

@[simp] lemma Q_zero : Q 0 = 1 := by simp [Q]

@[simp] lemma Q_cons (p : ℕ) (M : Weights) : Q (p ::ₘ M) = (1 - X^p) * Q M := by
  simp [Q]

lemma Q_add (M N : Weights) : Q (M+N) = Q M * Q N := by simp [Q]

lemma Q_ne_zero {M : Weights} (hM : Positive M) : Q M ≠ 0 := by
  intro hz
  obtain ⟨p, hp, he⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hz)
  have h : (X : R)^0 = X^p := by rw [pow_zero]; exact sub_eq_zero.mp he
  exact (hM p hp).ne (power_inj h)

lemma head_ne_zero (d : ℕ) {M : Weights} (hM : Positive M) : head d M ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ X_ne_zero) (Q_ne_zero hM)

lemma head_mul (a b : ℕ) (M N : Weights) :
    head a M * head b N = X^(a+b) * Q (M+N) := by
  rw [head, head, Q_add, pow_add]
  ring

lemma double_swap (a b : ℕ) (M N : Weights) : double a b M N = double b a N M := by
  simp only [double, map_mul]
  ring

@[simp] lemma eval_P (M : Weights) : eval 0 (P M) = 1 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons p M ih => simp [factor, ih]

lemma P_ne_zero (M : Weights) : P M ≠ 0 := by
  intro hz
  have h := eval_P M
  simp [hz] at h

lemma factor_ne_zero (p : ℕ) : factor p ≠ 0 := by
  simpa only [P_cons, P_zero, mul_one] using P_ne_zero (p ::ₘ 0)

lemma factor_degree_lt (p : ℕ) :
    (1 : B).natDegree < (X * C (X^p : R)).natDegree := by
  rw [natDegree_X_mul (C_ne_zero.mpr (pow_ne_zero _ X_ne_zero))]
  simp

lemma P_degree (M : Weights) : (P M).natDegree = M.card := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons p M ih =>
    rw [P_cons, natDegree_mul (factor_ne_zero p) (P_ne_zero M), ih, factor,
        natDegree_add_eq_right_of_natDegree_lt (factor_degree_lt p),
        natDegree_X_mul (C_ne_zero.mpr (pow_ne_zero _ X_ne_zero))]
    simp [add_comm]

lemma P_leading (M : Weights) : (P M).leadingCoeff = X^M.sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons p M ih =>
    rw [P_cons, leadingCoeff_mul, ih, factor,
        leadingCoeff_add_of_degree_lt (degree_lt_degree (factor_degree_lt p))]
    simp [pow_add]

/-- The two variables are evaluated independently, first Y, then g. -/
def atPoint (y g : ℚ) : B →+* ℚ := eval₂RingHom (evalRingHom y) g

@[simp] lemma atPoint_C (y g : ℚ) (f : R) : atPoint y g (C f) = eval y f := by
  simp [atPoint]

@[simp] lemma atPoint_X (y g : ℚ) : atPoint y g X = g := by simp [atPoint]

def atRoot (y : ℚ) (r : ℕ) : B →+* ℚ := atPoint y (-(y^r)⁻¹)

lemma root_factor (y : ℚ) (r p : ℕ) :
    atRoot y r (factor p) = 1 - (y^r)⁻¹ * y^p := by
  simp [atRoot, factor, sub_eq_add_neg]

/-- Each such polynomial can be separated from any isolated-vertex factor
by one of the two reciprocal specializations of Y. -/
def Separated (F : B) : Prop :=
  ∀ r : ℕ, atRoot 2 r F ≠ 0 ∨ atRoot 2⁻¹ r F ≠ 0

lemma separated_one : Separated 1 := by
  intro r
  simp

lemma factor_root_iff {y : ℚ} (hy : y = 2 ∨ y = 2⁻¹) (r p : ℕ) :
    atRoot y r (factor p) = 0 ↔ p = r := by
  have h0 : y ≠ 0 := by rcases hy with rfl|rfl <;> norm_num
  have hinj : Function.Injective (fun n : ℕ => y^n) := by
    have h₂ := (pow_right_strictMono₀ (by norm_num : (1:ℚ) < 2)).injective
    rcases hy with rfl|rfl
    · exact h₂
    intro i j h
    simp only [inv_pow, inv_inj] at h
    exact h₂ h
  rw [root_factor, sub_eq_zero, eq_comm, inv_mul_eq_one₀ (pow_ne_zero _ h0)]
  exact hinj.eq_iff.trans eq_comm

lemma P_root_iff {y : ℚ} (hy : y = 2 ∨ y = 2⁻¹) (r : ℕ) (M : Weights) :
    atRoot y r (P M) = 0 ↔ r ∈ M := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons p M ih =>
    rw [P_cons, map_mul, mul_eq_zero, ih, factor_root_iff hy, Multiset.mem_cons, eq_comm (a:=p)]

lemma root_transfer {F G : B} {M N : Weights} (hG : Separated G)
    (h : P M * F = P N * G) : M ⊆ N := by
  intro r hr
  have step {y : ℚ} (hy : y = 2 ∨ y = 2⁻¹) (ne : atRoot y r G ≠ 0) : r ∈ N := by
    have e := congrArg (atRoot y r) h
    rw [map_mul, map_mul, (P_root_iff hy r M).mpr hr, zero_mul] at e
    exact (P_root_iff hy r N).mp ((mul_eq_zero.mp e.symm).resolve_right ne)
  rcases hG r with h₂|h₂
  · exact step (.inl rfl) h₂
  · exact step (.inr rfl) h₂

/-- Cancellation at a root is repeated one occurrence at a time. -/
theorem isolate_separation {F G : B} {M N : Weights} (hF : Separated F) (hG : Separated G)
    (h : P M * F = P N * G) : M = N ∧ F = G := by
  induction M using Multiset.induction_on generalizing N with
  | empty =>
    have hN : N = 0 := Multiset.subset_zero.mp (root_transfer hF h.symm)
    subst N
    simpa using h
  | cons p M ih =>
    obtain ⟨T,rfl⟩ := Multiset.exists_cons_of_mem (root_transfer hG h (Multiset.mem_cons_self p M))
    rw [P_cons, P_cons, mul_assoc, mul_assoc] at h
    obtain ⟨rfl,e⟩ := ih (mul_left_cancel₀ (factor_ne_zero p) h)
    exact ⟨rfl,e⟩

theorem P_injective : Function.Injective P := by
  intro M N h
  exact (isolate_separation separated_one separated_one (congrArg (· * 1) h)).1

end D7.Zero
end

-- Original module D7.ZeroFiber
/-!
# Specializing the full three-state sum to the weighted zero forest

The value at x = z = 0 is computed in the two-variable polynomial
ring, using g = Y X and v = -1-X.  This avoids divisions even when a
message vanishes.  Injectivity of X ↦ Y X removes the auxiliary scale.
-/
noncomputable section
open Polynomial
namespace D7.Trunk
open D7.Zero

def widths (s : Side) : Weights := (zeroRows s).map Multiset.card
def degree (s : Side) := (active s).card

lemma widths_positive (s : Side) : Positive (widths s) := by
  intro p hp
  obtain ⟨r,hr,rfl⟩ := Multiset.mem_map.mp hp
  obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp hr
  exact Multiset.card_pos.mpr (Multiset.mem_filter.mp (Multiset.mem_filter.mp hb).1).2

lemma widths_cons (b : Limb) (s : Side) :
    widths (b ::ₘ s) = if b≠0 ∧ label b=0 then (row b).card ::ₘ widths s else widths s := by
  by_cases h : row b=0
  · have he : b≠0 → label b≠0 := by
      intro hn hl
      apply hn
      exact tag_injective ((show tag b=(0,0) from Prod.ext hl h).trans tag_nil.symm)
    by_cases k : b=0
    · subst b; simp [widths,zeroRows,children,nil_row]
    simp [widths,zeroRows,children,h,he k]
  have k : b≠0 := by rintro rfl; exact h nil_row
  by_cases l : label b=0 <;> simp [widths,zeroRows,children,h,k,l]

def Y : B := C (X : R)
def scale : B →+* B := compRingHom (X * Y)

lemma scale_X : scale X=X*Y := X_comp
lemma scale_C (a : R) : scale (C a)=C a := C_comp

lemma scale_injective : Function.Injective scale := by
  intro f g h
  have hz : (f-g).comp (X * Y)=0 := by
    change scale (f-g)=0
    rw [map_sub,h,sub_self]
  rcases comp_eq_zero_iff.mp hz with eq|⟨_,eq⟩
  · exact sub_eq_zero.mp eq
  have hc := congrArg (fun f : B => f.coeff 1) eq
  simp [Y] at hc

def vec (n : ℕ) (a : Edges.Shape n) :=
  State.message 0 (-1-X) Y 0 (X*Y) n a

lemma tip_states (a : Star) : vec 1 a 0=1 ∧ vec 1 a 2=if a=0 then 0 else Y := by
  let w : State.Vector3 B := fun i => (Multiset.map (fun _ : Unit => State.tip (0:B) i) a).prod
  have hc : vec 1 a = if a.card=0 then State.tip 0 else State.transfer 0 (-1-X) Y (X*Y) w := by
    rfl
  rw [hc]
  by_cases h : a=0
  · subst a
    simp [State.tip]
  have hp : a.card ≠ 0 := mt Multiset.card_eq_zero.mp h
  simp [hp,h,State.transfer,w,State.tip,Multiset.map_const',zero_pow]

def headValue (b : Limb) : B := if label b=0 then Y^(row b).card else 0

lemma limb_entries (b : Limb) : (b.map fun a : Star => vec 1 a 0).prod=1 ∧
    (b.map fun a : Star => vec 1 a 2).prod=headValue b := by
  induction b using Multiset.induction_on with
  | empty => simp [headValue,label,row]
  | cons a b h =>
    rw [Multiset.map_cons,Multiset.map_cons,Multiset.prod_cons,Multiset.prod_cons,
      (tip_states a).1,(tip_states a).2,h.1,h.2]
    by_cases ha : a=0
    · simp [headValue,ha,label]
    simp [headValue,ha,Ne.symm ha,label,row,pow_succ,mul_comm,apply_ite (f:=(Y * ·))]

lemma limb_states (b : Limb) (hb : b ≠ 0) :
    vec 2 b 0=1 + X*Y*headValue b ∧ vec 2 b 2=Y*(1-headValue b) := by
  let w : State.Vector3 B := fun i => (b.map (fun a : Star => vec 1 a i)).prod
  have hc : vec 2 b=if b.card=0 then State.tip 0 else State.transfer 0 (-1-X) Y (X*Y) w := by
    rfl
  rw [hc,ite_eq_right (mt Multiset.card_eq_zero.mp hb)]
  have h₀ : w 0=1 := (limb_entries b).1
  have h₂ : w 2=headValue b := (limb_entries b).2
  simp [State.transfer,h₀,h₂]
  ring

def headTerm (s : Side) : R :=
  if leaves s=0 then Zero.head (degree s) (widths s) else 0

lemma side_states (s : Side) :
    (s.map fun b : Limb => vec 2 b 0).prod=scale (P (widths s)) ∧
    (s.map fun b : Limb => vec 2 b 2).prod=C (headTerm s) := by
  induction s using Multiset.induction_on with
  | empty => simp [widths,zeroRows,children,headTerm,leaves,Zero.head,degree,active]
  | cons b s h =>
    rw [Multiset.map_cons,Multiset.prod_cons,Multiset.map_cons,Multiset.prod_cons,h.1,h.2]
    by_cases hb : b=0
    · subst b
      have he : vec 2 (0:Limb)=State.tip 0 := rfl
      simp [he,State.tip,widths_cons,headTerm,leaves]
    rw [(limb_states b hb).1,(limb_states b hb).2,widths_cons]
    by_cases hl : label b=0 <;>
      by_cases hs : leaves s=0 <;>
        simp [hb,hl,headValue,headTerm,Zero.head,widths_cons,degree,active,
          show leaves (b ::ₘ s)=leaves s from by simp [leaves,Ne.symm hb],hs,
          D7.Zero.factor,scale_X,scale_C,Y,pow_succ] <;> ring

def zeroInv (s t : Side) : B :=
  P (widths s)*P (widths t) + X *
    (C (headTerm s)*P (widths t) + C (headTerm t)*P (widths s) - C (headTerm s*headTerm t))

theorem zero_fibre (s t : Side) :
    State.scaledCore (n:=2) 0 (-1-X) Y 0 (X*Y) s t = Y * scale (zeroInv s t) := by
  let w : Side → State.Vector3 B := fun a => State.side (n:=2) 0 (-1-X) Y 0 (X*Y) a
  have a : w s 0=scale (P (widths s)) := (side_states s).1
  have b : w s 2=C (headTerm s) := (side_states s).2
  have c : w t 0=scale (P (widths t)) := (side_states t).1
  have d : w t 2=C (headTerm t) := (side_states t).2
  change State.joined 0 (-1-X) Y (X*Y) (w s) (w t) = _
  simp [State.joined,Fin.sum_univ_three,State.vertex,State.transfer,
    a,b,c,d,zeroInv,scale_X,scale_C]
  ring

theorem Match.zeroInvariant {s t u w : Side} (m : Match s t u w) :
    zeroInv s t=zeroInv u w := by
  have h := m.core 0 (-1-X) Y 0 (X*Y) (by ring)
  rw [zero_fibre,zero_fibre] at h
  exact scale_injective (mul_left_cancel₀ (C_ne_zero.mpr X_ne_zero) h)

end D7.Trunk
end

-- Original module D7.PeelWeight
/-!
# The weighted substitution for removing zero vertices

Give an ordinary colour i weight t wᵢ and transfer coefficient −t wᵢ.
One extra colour has weight 1−t ∑ wᵢ and coefficient −1. On a component
of size j this realizes tʲ xⱼ + (−1)^(j−1)(1−t x₁) at the signed moment
xⱼ of the ordinary colours. All subsequent computations are polynomial.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Cuts D7.Trunk D7.Palette

variable {ι : Type} [Fintype ι] (w : ι → ℚ)

def qa : Option ι → R
  | none => 1 - X * C (∑ i, w i)
  | some i => X * C (w i)

omit [Fintype ι] in
def qr : Option ι → R
  | none => -1
  | some i => -(X * C (w i))

def traceW (W : Option ι → R) : R := ∑ i, C (w i) * W (some i)

def stepW (W : Option ι → R) : Option ι → R
  | none => traceW w W
  | some i => traceW w W - C (w i) * W (some i)

def tableW (u : Table) := State.entry (qa w) (qr w) u

def sendW (u : Table) := State.push (qa w) (qr w) (tableW w u)

def test (s t : Trunk.Side) : R :=
  State.evaluate (qa w) (qr w) (cutTable (n:=2) s t)

lemma test_equal {s t u v : Trunk.Side} (m : Trunk.Match s t u v) : test w s t = test w u v :=
  congrArg (State.evaluate (qa w) (qr w)) m.cuts

lemma probe_x (n : ℕ) : probe w (MvPolynomial.X n) = sign n * moment w n := by
  simp [probe]

lemma trace_constant : traceW w (fun _ => 1) = C (∑ i, w i) := by
  simp [traceW]

lemma trace_scale (p : R) (W : Option ι → R) :
    traceW w (fun i => p * W i) = p * traceW w W := by
  rw [traceW, traceW, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro _ _
  ring

lemma step_scale (p : R) (W : Option ι → R) (i : Option ι) :
    stepW w (fun j => p * W j) i = p * stepW w W i := by
  cases i <;> simp only [stepW, trace_scale]
  ring

lemma push_some (W : Option ι → R) (i : ι) :
    State.push (qa w) (qr w) W (some i) =
      X * stepW w W (some i) + qa w none * W none := by
  rw [State.push, Fintype.sum_option]
  simp only [qa, qr, stepW, traceW, mul_assoc, ← Finset.mul_sum]
  ring

lemma push_none (W : Option ι → R) :
    State.push (qa w) (qr w) W none =
      X * (traceW w W - C (∑ i, w i) * W none) := by
  rw [State.push, Fintype.sum_option]
  simp only [qa, qr, traceW, mul_assoc, ← Finset.mul_sum]
  ring

lemma push_positive (W : Option ι → R) (h : W none = 0) (i : Option ι) :
    State.push (qa w) (qr w) W i = X * stepW w W i := by
  cases i with
  | none => rw [push_none, h, mul_zero, sub_zero]; rfl
  | some i => rw [push_some, h, mul_zero, add_zero]

def leafW : Option ι → R
  | none => 0
  | some i => 1 - X * C (w i)

lemma send_leaf (i : Option ι) : sendW w leaf i = leafW w i := by
  have e : tableW w leaf = fun _ => 1 := funext fun i => State.entry_leaf _ _ _
  rw [sendW, e]
  cases i with
  | none => rw [push_none, trace_constant]; simp [leafW]
  | some i => rw [push_some, stepW, trace_constant, qa, leafW]; ring

lemma table_centre {n : ℕ} (s : Multiset (Edges.Shape n)) (i : Option ι) :
    tableW w (centre s) i = (s.map fun x => sendW w (rooted n x) i).prod :=
  State.entry_centre _ _ _ _

lemma star_entry (u : Trunk.Star) (i : Option ι) :
    tableW w (rooted 1 u) i = (leafW w i)^u.card := by
  change tableW w (centre (n:=0) u) i = _
  rw [table_centre (n:=0) w u]
  change (u.map fun _ => sendW w leaf i).prod = _
  rw [send_leaf, Multiset.map_const', Multiset.prod_replicate]

def termW (u : Trunk.Star) : Option ι → R :=
  if u = 0 then leafW w else stepW w (fun i => (leafW w i)^u.card)

lemma send_star (u : Trunk.Star) (i : Option ι) :
    sendW w (rooted 1 u) i = X^(if u = 0 then 0 else 1) * termW w u i := by
  by_cases hu : u = 0
  · subst u
    have e : rooted 1 (0 : Trunk.Star) = leaf := by
      change sprout (rooted 0) (Multiset.toList (0 : Multiset (Edges.Shape 0))) = leaf
      rw [Multiset.toList_zero]
      rfl
    rw [e]
    simp [send_leaf,termW]
  have e : tableW w (rooted 1 u) = fun j => (leafW w j)^u.card := funext (star_entry w u)
  have h0 : (leafW w none)^u.card = 0 := by
    rw [leafW, zero_pow (mt Multiset.card_eq_zero.mp hu)]
  rw [sendW, e, push_positive w _ h0]
  simp [termW, hu]

end D7.Zero
end

-- Original module D7.PeelFactor
/-!
# Exact t factors below a centre

Each positive vertex supplies one factor. When a centre takes the extra
colour, every zero child supplies one further factor. The coefficients
after removing these factors are computed in the next module.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Cuts D7.Trunk

variable {ι : Type} [Fintype ι] (w : ι → ℚ)

def limbW (b : Limb) (i : Option ι) : R := (b.map fun u => termW w u i).prod

lemma row_card (b : Limb) :
    (b.map fun u => if u = 0 then 0 else 1).sum = (row b).card := by
  induction b using Multiset.induction_on with
  | empty => simp [row]
  | cons u b ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih]
    by_cases h : u=0 <;> simp [row,h,add_comm]

lemma limb_entry (b : Limb) :
    tableW w (rooted 2 b) = fun i => X^(row b).card * limbW w b i := by
  funext i
  change tableW w (centre (n:=1) b) i = _
  rw [table_centre (n:=1) w b]
  change (b.map fun u : Trunk.Star => sendW w (rooted 1 u) i).prod = _
  have e : (fun u : Trunk.Star => sendW w (rooted 1 u) i) =
      fun u => X^(if u = 0 then 0 else 1) * termW w u i := funext fun u => send_star w u i
  rw [e,Multiset.prod_map_mul, State.product_powers, row_card]
  rfl

lemma limb_vanish {b : Limb} (h : label b ≠ 0) : limbW w b none = 0 := by
  have hm : (0 : Trunk.Star) ∈ b := Multiset.count_pos.mp (Nat.pos_of_ne_zero h)
  apply Multiset.prod_eq_zero_iff.mpr
  exact Multiset.mem_map.mpr ⟨0, hm, by simp [termW, leafW]⟩

def childCost (b : Limb) := (row b).card + if label b = 0 then 0 else 1

def zeroChild (b : Limb) := if b ≠ 0 ∧ label b = 0 then 1 else 0

def belowCost (s : Trunk.Side) := (s.map childCost).sum

def branchW (b : Limb) : Option ι → R :=
  if b = 0 then leafW w
  else if label b = 0 then
    fun i => match i with
      | some j => X * stepW w (limbW w b) (some j) + qa w none * limbW w b none
      | none => traceW w (limbW w b) - C (∑ j, w j) * limbW w b none
  else stepW w (limbW w b)

def sideW (s : Trunk.Side) (i : Option ι) : R := (s.map fun b => branchW w b i).prod

lemma limb_nil : rooted 2 (0 : Limb) = leaf := by
  change sprout (rooted 1) (Multiset.toList (0 : Multiset (Edges.Shape 1))) = leaf
  rw [Multiset.toList_zero]
  rfl

lemma send_limb_some (b : Limb) (i : ι) :
    sendW w (rooted 2 b) (some i) = X^(childCost b) * branchW w b (some i) := by
  by_cases hb : b = 0
  · subst b
    rw [limb_nil, send_leaf]
    simp [childCost, row, label, branchW]
  rw [sendW, limb_entry, push_some, step_scale]
  by_cases hl : label b = 0
  · simp only [branchW, childCost, hb, hl, ite_true, ite_false, add_zero]
    ring
  · simp only [branchW, childCost, hb, hl, ite_false, limb_vanish w hl, pow_succ]
    ring

lemma send_limb_none (b : Limb) :
    sendW w (rooted 2 b) none = X^(childCost b + zeroChild b) * branchW w b none := by
  by_cases hb : b = 0
  · subst b
    rw [limb_nil, send_leaf]
    simp [branchW, leafW]
  rw [sendW, limb_entry, push_none, trace_scale]
  by_cases hl : label b = 0
  · simp [branchW, childCost, zeroChild, hb, hl, pow_succ]
    ring
  · simp [branchW, childCost, zeroChild, hb, hl, stepW, limb_vanish w hl, pow_succ]
    ring

lemma count_zeroChild (s : Trunk.Side) : (s.map zeroChild).sum = (widths s).card := by
  induction s using Multiset.induction_on with
  | empty => simp [widths,zeroRows,children]
  | cons b s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, widths_cons]
    unfold zeroChild
    split <;> simp [add_comm]

lemma centre_some (s : Trunk.Side) (i : ι) :
    tableW w (centre (n:=2) s) (some i) = X^(belowCost s) * sideW w s (some i) := by
  rw [table_centre (n:=2) w s]
  change (s.map fun b : Limb => sendW w (rooted 2 b) (some i)).prod = _
  have e : (fun b : Limb => sendW w (rooted 2 b) (some i)) =
      fun b => X^(childCost b) * branchW w b (some i) := funext fun b => send_limb_some w b i
  rw [e,Multiset.prod_map_mul, State.product_powers]
  rfl

lemma centre_none (s : Trunk.Side) :
    tableW w (centre (n:=2) s) none =
    X^(belowCost s + (widths s).card) * sideW w s none := by
  rw [table_centre (n:=2) w s]
  change (s.map fun b : Limb => sendW w (rooted 2 b) none).prod = _
  have e : (fun b : Limb => sendW w (rooted 2 b) none) =
      fun b => X^(childCost b + zeroChild b) * branchW w b none := funext (send_limb_none w)
  rw [e,Multiset.prod_map_mul, State.product_powers, Multiset.sum_map_add,count_zeroChild]
  rfl

lemma centre_vanish {s : Trunk.Side} (h : leaves s ≠ 0) : sideW w s none = 0 := by
  have hm : (0 : Limb) ∈ s := Multiset.count_pos.mp (Nat.pos_of_ne_zero h)
  apply Multiset.prod_eq_zero_iff.mpr
  exact Multiset.mem_map.mpr ⟨0, hm, by simp [branchW, leafW]⟩

end D7.Zero
end

-- Original module D7.PeelPositive
/-!
# Positive components in the original cut-table variables

The half tree left after deleting zero children has one leaf for each
terminal of a positive child. The forest after deleting its centre is
the product of these child stars. Both are encoded from actual cut
tables; the signed moment probes separate their polynomials.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Cuts D7.Trunk D7.Palette

abbrev PolyU := Power.Ring

def U (u : Table) : PolyU := Power.encode (fun _ => 1) (data u)
def x₁ : PolyU := MvPolynomial.X 1

def childStar (p : ℕ) : Table := centre (n:=0) (Trunk.star p)
def posStars (s : Trunk.Side) : Limb :=
  (s.filter fun b => label b ≠ 0).map fun b => Trunk.star (row b).card

def rootTable (s : Trunk.Side) : Table := centre (n:=1) (posStars s)
def withRoot (s : Trunk.Side) : PolyU := U (rootTable s)
def withoutRoot (s : Trunk.Side) : PolyU :=
  ((posStars s).map fun z : Trunk.Star => U (rooted 1 z)).prod

def withPair (s t : Trunk.Side) : PolyU := U (graft (rootTable s) (rootTable t))

def extras (s : Trunk.Side) : PolyU := x₁^(widths s).sum

def correction (p : ℕ) : PolyU := U (childStar p) - x₁ * x₁^p

def zeroProduct (s : Trunk.Side) : PolyU := ((widths s).map correction).prod

variable {ι : Type} [Fintype ι] (w : ι → ℚ)

def openAgree (u : Table) :=
  ∀ i, Colours.coloured w i u = w i * State.entry w (-w) u i

lemma close_probe {u : Table} (hu : openAgree w u) :
    probe w (U u) = ∑ i, w i * State.entry w (-w) u i := by
  rw [U, Colours.probe_table, Colours.view_eq]
  exact Finset.sum_congr rfl (fun i _ => hu i)

lemma agree_graft {u v : Table} (hu : openAgree w u) (hv : openAgree w v) :
    openAgree w (graft u v) := by
  intro i
  have e : Colours.view w v = ∑ j, w j * State.entry w (-w) v j := by
    rw [← close_probe w hv, U, Colours.probe_table]
  rw [Colours.coloured_graft, State.entry_graft, hu, hv, e, State.push, Pi.neg_apply]
  ring

lemma open_leaf : openAgree w leaf := by
  intro i
  rw [State.entry_leaf]
  simp [Colours.coloured, leaf, Colours.marked, Power.term]

lemma open_sprout {α : Type} (f : α → Table) (hf : ∀ x, openAgree w (f x)) (l : List α) :
    openAgree w (sprout f l) := by
  induction l with
  | nil => exact open_leaf w
  | cons x l ih => exact agree_graft w ih (hf x)

lemma open_rooted (n : ℕ) (z : Edges.Shape n) : openAgree w (rooted n z) := by
  induction n with
  | zero => exact open_leaf w
  | succ n ih => exact open_sprout w (rooted n) ih (Multiset.toList z)

lemma open_root (s : Trunk.Side) : openAgree w (rootTable s) :=
  open_sprout w (rooted 1) (open_rooted w 1) (posStars s).toList

lemma open_child (p : ℕ) : openAgree w (childStar p) :=
  open_sprout w (rooted 0) (open_rooted w 0) (Trunk.star p).toList

lemma probe_one : probe w x₁ = ∑ i, w i := by
  rw [x₁, probe_x]
  simp [sign, moment]

lemma open_child_entry (p : ℕ) (i : ι) :
    State.entry w (-w) (childStar p) i = ((∑ j, w j) - w i)^p := by
  rw [childStar, State.entry_centre (n:=0) w (-w) (Trunk.star p)]
  change ((Trunk.star p).map fun _ : Unit => State.push w (-w) (State.entry w (-w) leaf) i).prod = _
  simp [Trunk.star, State.push, State.entry_leaf, sub_eq_add_neg]

lemma open_child_probe (p : ℕ) :
    probe w (U (childStar p)) = ∑ i, w i * ((∑ j, w j) - w i)^p := by
  rw [close_probe w (open_child w p)]
  simp only [open_child_entry]

lemma entry_step (b : Limb) (s : Trunk.Side) (i : ι) :
    State.entry w (-w) (rootTable (b ::ₘ s)) i =
      (if label b = 0 then 1 else State.push w (-w) (State.entry w (-w)
        (childStar (row b).card)) i) * State.entry w (-w) (rootTable s) i := by
  have e (t : Trunk.Side) : State.entry w (-w) (rootTable t) i =
      ((posStars t).map fun z : Trunk.Star => State.push w (-w) (State.entry w (-w)
        (rooted 1 z)) i).prod := State.entry_centre (n:=1) w (-w) (posStars t) i
  rw [e,e]
  by_cases h : label b = 0
  · simp [posStars,h]
  rw [ite_eq_right h]
  have k : posStars (b ::ₘ s) = Trunk.star (row b).card ::ₘ posStars s := by
    simp [posStars,h]
  rw [k,Multiset.map_cons,Multiset.prod_cons]
  rfl

lemma deleted_step (b : Limb) (s : Trunk.Side) :
    withoutRoot (b ::ₘ s) =
      (if label b = 0 then 1 else U (childStar (row b).card)) * withoutRoot s := by
  by_cases h : label b = 0
  · simp [posStars,h,withoutRoot]
  have k : posStars (b ::ₘ s) = Trunk.star (row b).card ::ₘ posStars s := by
    simp [posStars,h]
  rw [ite_eq_right h,withoutRoot, k,Multiset.map_cons,Multiset.prod_cons]
  rfl

end D7.Zero
end

-- Original module D7.PeelLeading
/-!
# Constant coefficients after removing the forced powers of t

An ordinary parent sees a deleted zero child as isolated terminals.
An extra-colour parent sees the star polynomial of that child minus the
polynomial of all its isolated vertices. These identities distinguish
the two corrections at a unique zero edge.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Cuts D7.Trunk D7.Palette

def start : R →+* ℚ := evalRingHom 0

@[simp] lemma start_X : start X = 0 := eval_X
@[simp] lemma start_C (a : ℚ) : start (C a) = a := eval_C

variable {ι : Type} [Fintype ι] (w : ι → ℚ)

lemma start_trace (W : Option ι → R) :
    start (traceW w W) = ∑ i, w i * start (W (some i)) := by
  simp [traceW]

lemma start_term_some (u : Trunk.Star) (i : ι) :
    start (termW w u (some i)) = if u = 0 then 1 else (∑ j, w j) - w i := by
  by_cases hu : u=0 <;> simp [termW,hu,leafW,stepW,start_trace]

lemma start_term_none (u : Trunk.Star) :
    start (termW w u none) = if u = 0 then 0 else ∑ j, w j := by
  by_cases hu : u=0 <;> simp [termW,hu,leafW,stepW,start_trace]

lemma start_limb_some (b : Limb) (i : ι) :
    start (limbW w b (some i)) = ((∑ j, w j) - w i)^(row b).card := by
  induction b using Multiset.induction_on with
  | empty => simp [limbW,row]
  | cons u b ih =>
    rw [limbW,Multiset.map_cons,Multiset.prod_cons,map_mul,start_term_some,← limbW,ih]
    by_cases hu : u = 0 <;> simp [hu,row,pow_succ,mul_comm]

lemma start_limb_none {b : Limb} (hb : label b = 0) :
    start (limbW w b none) = (∑ j, w j)^(row b).card := by
  induction b using Multiset.induction_on with
  | empty => simp [limbW,row]
  | cons u b ih =>
    have hu : u ≠ 0 := by
      rintro rfl
      simp [label] at hb
    have hb' : label b = 0 := by simpa [label,hu,Ne.symm hu] using hb
    rw [limbW,Multiset.map_cons,Multiset.prod_cons,map_mul,start_term_none,← limbW,ih hb']
    simp [hu,row,pow_succ,mul_comm]

lemma start_limb_trace (b : Limb) :
    start (traceW w (limbW w b)) = probe w (U (childStar (row b).card)) := by
  rw [start_trace, open_child_probe]
  simp only [start_limb_some]

lemma start_branch_some (b : Limb) (i : ι) :
    start (branchW w b (some i)) =
      if label b = 0 then (∑ j, w j)^(row b).card
      else State.push w (-w) (State.entry w (-w) (childStar (row b).card)) i := by
  by_cases hb : b=0
  · subst b
    simp [branchW,leafW,label,row]
  by_cases hl : label b=0
  · simp [branchW,hb,hl,qa,start_limb_none w hl]
  simp [branchW,hb,hl,stepW,start_trace,start_limb_some,State.push,
    open_child_entry,sub_eq_add_neg]

lemma start_branch_none {b : Limb} (hb : b ≠ 0) :
    start (branchW w b none) =
      probe w (if label b = 0 then correction (row b).card else U (childStar (row b).card)) := by
  by_cases hl : label b=0
  · simp [branchW,hb,hl,start_limb_trace,start_limb_none w hl,correction,probe_one]
  simp [branchW,hb,hl,stepW,start_limb_trace]

lemma extras_step (b : Limb) (s : Trunk.Side) :
    extras (b ::ₘ s) = (if label b=0 then x₁^(row b).card else 1) * extras s := by
  rw [extras,extras,widths_cons]
  by_cases hb : b = 0
  · subst b
    simp [label,row]
  by_cases hl : label b = 0 <;> simp [hb,hl,pow_add]

lemma start_side_some (s : Trunk.Side) (i : ι) :
    start (sideW w s (some i)) = probe w (extras s) * State.entry w (-w) (rootTable s) i := by
  induction s using Multiset.induction_on with
  | empty =>
    have h : rootTable 0 = leaf := limb_nil
    simp [sideW,h,State.entry_leaf,extras,widths,zeroRows,children]
  | cons b s ih =>
    rw [sideW,Multiset.map_cons,Multiset.prod_cons,map_mul,start_branch_some,← sideW,ih,
        entry_step,extras_step,map_mul]
    by_cases hl : label b = 0 <;> simp [hl,probe_one] <;> ring

lemma start_side_none {s : Trunk.Side} (hs : leaves s = 0) :
    start (sideW w s none) = probe w (withoutRoot s * zeroProduct s) := by
  induction s using Multiset.induction_on with
  | empty => simp [sideW,withoutRoot,posStars,zeroProduct,widths,zeroRows,children]
  | cons b s ih =>
    have hb : b ≠ 0 := by
      rintro rfl
      simp [leaves] at hs
    have hs' : leaves s = 0 := by simpa [leaves,hb,Ne.symm hb] using hs
    rw [sideW,Multiset.map_cons,Multiset.prod_cons,map_mul,start_branch_none w hb,← sideW,
        ih hs',deleted_step]
    by_cases hl : label b = 0 <;> simp [zeroProduct,widths_cons,hb,hl] <;> ring

lemma start_side_trace (s : Trunk.Side) :
    start (traceW w (sideW w s)) = probe w (extras s * withRoot s) := by
  rw [start_trace, map_mul, withRoot, close_probe w (open_root w s), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [start_side_some]
  ring

end D7.Zero
end

-- Original module D7.PeelJoin
/-!
# Joining the two centres in the weighted substitution

The first term uses ordinary colours on both centres. The next two
terms use the extra colour once, and the negative term accounts for
both its occurrences after summing over the central edge.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Cuts D7.Trunk D7.Palette

variable {ι : Type} [Fintype ι] (w : ι → ℚ)

def togetherW (S T : Option ι → R) : R :=
  ∑ i, C (w i) * (S (some i) * stepW w T (some i))

def joint (s t : Trunk.Side) := togetherW w (sideW w s) (sideW w t)

def lone (s : Trunk.Side) := traceW w (sideW w s)

def hidden (s : Trunk.Side) : R := X^(widths s).card * sideW w s none

def residual (s t : Trunk.Side) : R :=
  X * joint w s t + qa w none *
    (lone w s * hidden w t + hidden w s * lone w t -
       C (∑ i, w i) * hidden w s * hidden w t)

lemma joint_probe (s t : Trunk.Side) :
    start (joint w s t) = probe w (extras s * extras t * withPair s t) := by
  rw [joint,togetherW,map_sum,map_mul,map_mul,withPair,close_probe w
    (agree_graft w (open_root w s) (open_root w t)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,start_C,map_mul,start_side_some,stepW,map_sub,start_trace,
    map_mul,start_C,start_side_some,State.entry_graft,State.push,Pi.neg_apply]
  simp only [start_side_some, mul_left_comm (w _) (probe w (extras t)),
    ← Finset.mul_sum]
  ring

lemma central_sum (S T : Option ι → R) :
    (∑ i, qa w i * (S i * State.push (qa w) (qr w) T i)) =
      X * (X * togetherW w S T + qa w none *
        (traceW w S * T none + S none * traceW w T -
          C (∑ i, w i) * S none * T none)) := by
  rw [Fintype.sum_option, push_none]
  have e (i : ι) : qa w (some i) * (S (some i) * State.push (qa w) (qr w) T (some i)) =
      X^2 * (C (w i) * (S (some i) * stepW w T (some i))) +
      (X * qa w none * T none) * (C (w i) * S (some i)) := by
    simp only [push_some,qa]
    ring
  simp only [e,Finset.sum_add_distrib,← Finset.mul_sum,togetherW,traceW]
  ring

lemma table_trace (s : Trunk.Side) :
    traceW w (tableW w (centre (n:=2) s)) = X^(belowCost s) * lone w s := by
  rw [traceW, lone, traceW, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [centre_some]
  ring

lemma table_hidden (s : Trunk.Side) :
    tableW w (centre (n:=2) s) none = X^(belowCost s) * hidden w s := by
  rw [centre_none,hidden,pow_add,mul_assoc]

lemma table_joint (s t : Trunk.Side) :
    togetherW w (tableW w (centre (n:=2) s)) (tableW w (centre (n:=2) t)) =
      X^(belowCost s) * X^(belowCost t) * joint w s t := by
  rw [joint,togetherW,togetherW,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [stepW, stepW, table_trace, centre_some, centre_some, lone]
  ring

/-- Exact factorization in the grading variable. -/
theorem peel_factor (s t : Trunk.Side) :
    test w s t = X^(belowCost s + belowCost t + 1) * residual w s t := by
  rw [test, State.evaluate_cutTable (n:=2) (qa w) (qr w) s t]
  change (∑ i, qa w i * (tableW w (centre (n:=2) s) i *
    State.push (qa w) (qr w) (tableW w (centre (n:=2) t)) i)) = _
  rw [central_sum, table_joint, table_trace, table_trace, table_hidden, table_hidden,
      residual, pow_succ, pow_add]
  ring

lemma joint_swap (s t : Trunk.Side) : joint w s t = joint w t s := by
  let S := sideW w s
  let T := sideW w t
  have e (S T : Option ι → R) : togetherW w S T =
      traceW w S * traceW w T - ∑ i, C (w i)^2 * S (some i) * T (some i) := by
    rw [togetherW,traceW,Finset.sum_mul,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [stepW]
    ring
  change togetherW w S T = togetherW w T S
  rw [e, e, mul_comm (traceW w S)]
  congr 1
  apply Finset.sum_congr rfl
  intro _ _
  ring

lemma test_swap (s t : Trunk.Side) : test w s t = test w t s := by
  rw [peel_factor, peel_factor, add_comm (belowCost s), residual, residual, joint_swap w s t]
  ring

end D7.Zero
end

-- Original module D7.PeelCount
/-!
# The grading index is an observable of the original tree

The forced powers below a centre count its positive children and all
terminals below them. Adding the centre itself when positive gives
exactly the number of types with a positive second coordinate.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk

def positiveTypes (m : Multiset Kind) := (m.filter fun p => p.2 ≠ 0).card

def sideCost (s : Trunk.Side) := belowCost s + if leaves s = 0 then 0 else 1

def positiveCount (s t : Trunk.Side) := sideCost s + sideCost t

lemma positiveTypes_add (m n : Multiset Kind) :
    positiveTypes (m+n) = positiveTypes m + positiveTypes n := by
  simp [positiveTypes]

lemma singleton_cost (p : Kind) :
    positiveTypes {p} = if p.2 = 0 then 0 else 1 := by
  change ((p ::ₘ (0 : Multiset Kind)).filter fun q => q.2 ≠ 0).card = _
  rw [Multiset.filter_cons]
  by_cases h : p.2 = 0 <;> simp [h]

lemma below_positive (b : Limb) : positiveTypes (State.below 2 b) = childCost b := by
  have e : positiveTypes ((row b).map tipType) = (row b).card := by
    have h : ((row b).map tipType).filter (fun p => p.2 ≠ 0) = (row b).map tipType := by
      apply Multiset.filter_eq_self.mpr
      intro x hx
      obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.mp hx
      exact (row_pos b p hp).ne'
    rw [positiveTypes,h,Multiset.card_map]
  rw [branch_level, positiveTypes_add,e,childCost]
  by_cases hb : b = 0
  · subst b
    simp [label,positiveTypes]
  rw [ite_eq_right hb, singleton_cost, add_comm]
  rfl

lemma below_cost (s : Trunk.Side) :
    positiveTypes ((s.map fun b : Limb => State.below 2 b).sum) = belowCost s := by
  induction s using Multiset.induction_on with
  | empty => simp [positiveTypes,belowCost]
  | cons b s ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,positiveTypes_add,below_positive,ih]
    simp [belowCost]

lemma side_cost (s : Trunk.Side) : positiveTypes (State.types (n:=2) s) = sideCost s := by
  change positiveTypes (State.label (n:=2) s ::ₘ
    (s.map fun b : Limb => State.below 2 b).sum) = _
  rw [side_level s,← Multiset.singleton_add,positiveTypes_add,below_cost,sideCost]
  rw [singleton_cost, add_comm]
  rfl

theorem positive_count_eq {s t u v : Trunk.Side} (m : Trunk.Match s t u v) :
    positiveCount s t = positiveCount u v := by
  have e := congrArg positiveTypes m.types
  rw [positiveTypes_add,positiveTypes_add,side_cost s,side_cost t,side_cost u,side_cost v] at e
  exact e

lemma positive_count_swap (s t : Trunk.Side) : positiveCount s t = positiveCount t s := add_comm _ _

end D7.Zero
end

-- Original module D7.PeelLayers
/-!
# The two lowest relevant layers

The component polynomials use the unsigned cut table. When a zero child
is incident with the unique zero edge, its isolated terminals are kept
inside the two-term correction; only the other side's isolated terminals
give a common power of x₁.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk D7.Palette

def edgeCut (RC DC RL DL : PolyU) : PolyU := RC * DL + DC * RL - x₁ * DC * DL

def centreEdge (s t : Trunk.Side) : PolyU :=
  edgeCut (withRoot s) (withoutRoot s) (withRoot t) (withoutRoot t)

def childEdge (s t : Trunk.Side) (p : ℕ) : PolyU :=
  edgeCut (withPair s t) (withoutRoot s * withRoot t) (U (childStar p)) (x₁^p)

def positiveForest (s t : Trunk.Side) : PolyU :=
  if leaves s = 0 then withoutRoot s * (extras t * withRoot t)
  else if leaves t = 0 then withoutRoot t * (extras s * withRoot s)
  else extras s * extras t * withPair s t

lemma at_power (n : ℕ) (f : R) : (X^n * f).coeff n = start f := by
  have h := coeff_X_pow_mul f n 0
  rw [zero_add, coeff_zero_eq_eval_zero] at h
  exact h

variable {ι : Type} [Fintype ι] (w : ι → ℚ)

lemma hidden_vanish {s : Trunk.Side} (hs : leaves s ≠ 0) : hidden w s = 0 := by
  rw [hidden, centre_vanish w hs, mul_zero]

lemma hidden_simple {s : Trunk.Side} (hs : leaves s = 0) (hm : widths s = 0) :
    start (hidden w s) = probe w (withoutRoot s) := by
  rw [hidden, hm, Multiset.card_zero, pow_zero, one_mul, start_side_none w hs, zeroProduct, hm]
  simp

lemma trace_simple {s : Trunk.Side} (hm : widths s = 0) :
    start (lone w s) = probe w (withRoot s) := by
  rw [lone, start_side_trace, extras, hm]
  simp

lemma both_positive {s t : Trunk.Side} (hs : leaves s ≠ 0) (ht : leaves t ≠ 0) :
    (test w s t).coeff (positiveCount s t) = probe w (positiveForest s t) := by
  have e : positiveCount s t = belowCost s + belowCost t + 1 + 1 := by
    simp only [positiveCount,sideCost,hs,ht,ite_false]
    omega
  rw [peel_factor,residual, hidden_vanish w hs, hidden_vanish w ht]
  simp only [mul_zero, zero_mul, add_zero, sub_zero]
  rw [← mul_assoc, ← pow_succ, e, at_power, joint_probe, positiveForest,
      ite_eq_right hs, ite_eq_right ht]

lemma one_zero {s t : Trunk.Side} (hs : leaves s = 0) (hm : widths s = 0)
    (ht : leaves t ≠ 0) :
    (test w s t).coeff (positiveCount s t) = probe w (positiveForest s t) := by
  have e : positiveCount s t = belowCost s + belowCost t + 1 := by
    simp [positiveCount,sideCost,hs,ht,add_assoc]
  rw [peel_factor,e,at_power,residual,hidden_vanish w ht,positiveForest,ite_eq_left hs]
  simp only [qa,map_add,map_mul,start_X,start_C,map_sub,map_one,map_zero,
    hidden_simple w hs hm,lone, start_side_trace]
  ring

lemma centres_layer {s t : Trunk.Side} (hs : leaves s = 0) (ht : leaves t = 0)
    (hm : widths s = 0) (hn : widths t = 0) :
    (test w s t).coeff (positiveCount s t + 1) = probe w (centreEdge s t) := by
  have e : positiveCount s t = belowCost s + belowCost t := by
    simp [positiveCount,sideCost,hs,ht]
  rw [peel_factor,e,at_power,residual,centreEdge,edgeCut]
  simp only [qa,map_add,map_mul,start_X,start_C,map_sub,map_one,hidden_simple w hs hm,
    hidden_simple w ht hn,trace_simple w hm,trace_simple w hn,probe_one]
  ring

lemma child_layer {s t : Trunk.Side} {p : ℕ} (hs : leaves s = 0)
    (hm : widths s = {p}) (ht : leaves t ≠ 0) :
    (test w s t).coeff (positiveCount s t + 1) = probe w (extras t * childEdge s t p) := by
  have e : positiveCount s t = belowCost s + belowCost t + 1 := by
    simp [positiveCount,sideCost,hs,ht,add_assoc]
  have residual_eq : residual w s t =
      X * (joint w s t + qa w none * sideW w s none * lone w t) := by
    rw [residual,hidden_vanish w ht,hidden,hm,Multiset.card_singleton,pow_one]
    ring
  rw [peel_factor,residual_eq,← mul_assoc,← pow_succ,e,at_power,map_add,joint_probe,
      map_mul start,map_mul start,start_side_none w hs,lone,start_side_trace,childEdge,edgeCut]
  have a : extras s = x₁^p := by simp [extras,hm]
  have b : zeroProduct s = correction p := by simp [zeroProduct,hm]
  rw [a,b,correction]
  simp only [qa,map_add,map_mul,start_X,start_C,map_sub,map_one,probe_one]
  ring

end D7.Zero
end

-- Original module D7.PeelRecover
/-!
# Reconstruction from the actual ordinary cut table

The two zero-edge placements use the centre-centre edge and a
centre-child edge respectively. In the second presentation the first
recorded side always carries the zero centre, independently of the
orientation of the entire tree.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk D7.Palette

def NoZeroEdge (s t : Trunk.Side) : Prop :=
  (leaves s ≠ 0 ∧ leaves t ≠ 0) ∨
  (leaves s = 0 ∧ widths s = 0 ∧ leaves t ≠ 0) ∨
  (leaves t = 0 ∧ widths t = 0 ∧ leaves s ≠ 0)

inductive Placement where
  | central (s t : Trunk.Side)
  | lateral (s t : Trunk.Side) (p : ℕ)

inductive OneZeroEdge : Trunk.Side → Trunk.Side → Placement → Prop where
  | central {s t : Trunk.Side} (hs : leaves s = 0) (ht : leaves t = 0)
      (hm : widths s = 0) (hn : widths t = 0) : OneZeroEdge s t (.central s t)
  | left {s t : Trunk.Side} {p : ℕ} (hs : leaves s = 0) (hm : widths s = {p})
      (ht : leaves t ≠ 0) : OneZeroEdge s t (.lateral s t p)
  | right {s t : Trunk.Side} {p : ℕ} (hs : leaves s = 0) (hm : widths s = {p})
      (ht : leaves t ≠ 0) : OneZeroEdge t s (.lateral s t p)

def isolates : Placement → Weights
  | .central _ _ => 0
  | .lateral _ t _ => widths t

def endpoints : Placement → Weights
  | .central s t => {degree s,degree t}
  | .lateral s _ p => {degree s,p}

def coreCut : Placement → PolyU
  | .central s t => centreEdge s t
  | .lateral s t p => childEdge s t p

def edgeOutput (e : Placement) : PolyU := x₁^(isolates e).sum * coreCut e

variable {s t u v : Trunk.Side} {e f : Placement}

lemma free_layer (h : NoZeroEdge s t) {ι : Type} [Fintype ι] (w : ι → ℚ) :
    (test w s t).coeff (positiveCount s t) = probe w (positiveForest s t) := by
  rcases h with ⟨hs,ht⟩|⟨hs,hm,ht⟩|⟨ht,hn,hs⟩
  · exact both_positive w hs ht
  · exact one_zero w hs hm ht
  rw [test_swap,positive_count_swap,one_zero w ht hn hs]
  simp [positiveForest,hs,ht]

lemma single_layer (h : OneZeroEdge s t e) {ι : Type} [Fintype ι] (w : ι → ℚ) :
    (test w s t).coeff (positiveCount s t + 1) = probe w (edgeOutput e) := by
  cases h with
  | central hs ht hm hn =>
    rw [centres_layer w hs ht hm hn]
    simp [edgeOutput,isolates,coreCut]
  | left hs hm ht => exact child_layer w hs hm ht
  | right hs hm ht =>
    rw [test_swap, positive_count_swap]
    exact child_layer w hs hm ht

/-- No zero edges: the positive induced forest polynomial, including
its singleton components, is recovered in the original variables. -/
theorem positive_recover (m : Trunk.Match s t u v) (h : NoZeroEdge s t)
    (h' : NoZeroEdge u v) : positiveForest s t = positiveForest u v := by
  apply separates
  intro ι _ w
  rw [← free_layer h, ← free_layer h', test_equal w m, positive_count_eq m]

/-- In the one-edge case the whole product, including isolated positive
vertices left behind by zero isolates, is recovered without knowing r. -/
theorem edge_output_eq (m : Trunk.Match s t u v) (h : OneZeroEdge s t e)
    (h' : OneZeroEdge u v f) : edgeOutput e = edgeOutput f := by
  apply separates
  intro ι _ w
  rw [← single_layer h, ← single_layer h', test_equal w m, positive_count_eq m]

/-- Cancelling the common power of x₁ recovers the exact central
correction once the total weight of the zero isolates is known. -/
theorem edge_recover (m : Trunk.Match s t u v) (h : OneZeroEdge s t e)
    (h' : OneZeroEdge u v f) (hr : (isolates e).sum = (isolates f).sum) :
    coreCut e = coreCut f := by
  have eq := edge_output_eq m h h'
  rw [edgeOutput, edgeOutput, hr] at eq
  exact mul_left_cancel₀ (pow_ne_zero _ (MvPolynomial.X_ne_zero 1)) eq

end D7.Zero
end

-- Original module D7.PeelSize
/-!
# The largest variable of a rooted cut polynomial

Each record has a nonempty open block and positive closed block sizes.
Exactly one record has no closed block. These facts and the number of
records are preserved by the actual graft operation on finite tables.
-/

noncomputable section
namespace D7.Zero
open D7.Cuts D7.Trunk

def Fits (n : ℕ) (x : Record) : Prop := x.extra + 1 + x.closed.sum = n ∧ Positive x.closed

def fullMark (x : Record) : ℤ := if x.closed = 0 then 1 else 0

structure TreeSize (n : ℕ) (s : Table) : Prop where
  pos : 0 < n
  fits : ∀ x ∈ s, Fits n x
  full : (s.map fullMark).sum = 1
  number : s.length = 2^(n-1)

lemma fits_join {m n : ℕ} {x y : Record} (hx : Fits m x) (hy : Fits n y) :
    Fits (m+n) (join x y) := by
  obtain ⟨h,p⟩ := hx
  obtain ⟨k,q⟩ := hy
  constructor
  · simp only [join, Multiset.sum_add]
    omega
  intro i hi
  rcases Multiset.mem_add.mp hi with hi|hi
  · exact p i hi
  exact q i hi

lemma fits_drop {m n : ℕ} {x y : Record} (hx : Fits m x) (hy : Fits n y) :
    Fits (m+n) (dropEdge x y) := by
  obtain ⟨h,p⟩ := hx
  obtain ⟨k,q⟩ := hy
  constructor
  · simp only [dropEdge,close, Multiset.sum_add,Multiset.sum_cons]
    omega
  intro i hi
  rcases Multiset.mem_add.mp hi with hi|hi
  · exact p i hi
  rcases Multiset.mem_cons.mp hi with rfl|hi
  · exact Nat.succ_pos _
  exact q i hi

lemma full_step (x y : Record) :
    fullMark (join x y) + fullMark (dropEdge x y) = fullMark x * fullMark y := by
  have a : x.closed + y.closed = 0 ↔ x.closed = 0 ∧ y.closed = 0 := by
    rw [← Multiset.card_eq_zero, Multiset.card_add, Nat.add_eq_zero_iff,
      Multiset.card_eq_zero, Multiset.card_eq_zero]
  have b : x.closed + close y ≠ 0 := by
    rw [Ne, ← Multiset.card_eq_zero, Multiset.card_add,close,Multiset.card_cons]
    omega
  change (if x.closed + y.closed = 0 then 1 else (0:ℤ)) +
    (if x.closed + close y = 0 then 1 else 0) = _
  rw [ite_eq_right b, add_zero]
  simp only [a]
  by_cases p : x.closed = 0 <;> by_cases q : y.closed = 0 <;> simp [fullMark,p,q]

lemma tree_leaf : TreeSize 1 leaf := by
  constructor
  · decide
  · simp [leaf,Fits,Positive]
  · simp [leaf,fullMark]
  · rfl

lemma tree_graft {m n : ℕ} {s t : Table} (hs : TreeSize m s) (ht : TreeSize n t) :
    TreeSize (m+n) (graft s t) := by
  constructor
  · exact Nat.add_pos_left hs.pos _
  · intro a ha
    obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp ha
    obtain ⟨y,hy,h⟩ := List.mem_flatMap.mp h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact fits_join (hs.fits _ hx) (ht.fits _ hy)
    exact fits_drop (hs.fits _ hx) (ht.fits _ hy)
  · simp only [graft,Graph.sum_flat,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil, add_zero,full_step,List.sum_map_mul_left,List.sum_map_mul_right,hs.full,ht.full,one_mul]
  · have e : m+n-1 = (m-1)+((n-1)+1) := by have := hs.pos; have := ht.pos; omega
    simp only [graft,List.length_flatMap,List.length_cons,List.length_nil,
      List.map_const',List.sum_const_nat,hs.number,ht.number,e,pow_add,pow_one]

lemma tree_sprout {α : Type} (f : α → Table) (size : α → ℕ)
    (h : ∀ a, TreeSize (size a) (f a)) (l : List α) :
    TreeSize (1+(l.map size).sum) (sprout f l) := by
  induction l with
  | nil => exact tree_leaf
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,add_comm (size a),← add_assoc]
    exact tree_graft ih (h a)

lemma tree_child (p : ℕ) : TreeSize (1+p) (childStar p) := by
  have e := tree_sprout (α:=Unit) (rooted 0) (fun _ => 1) (fun _ => tree_leaf)
    (Multiset.toList (Trunk.star p))
  simp only [List.map_const', List.sum_const_nat, Multiset.length_toList, Trunk.star,
    Multiset.card_replicate, mul_one] at e
  exact e

def starOrder (z : Trunk.Star) := 1+z.card
def rootOrder (s : Trunk.Side) := 1 + ((posStars s).map starOrder).sum

lemma tree_rooted_one (z : Trunk.Star) : TreeSize (starOrder z) (rooted 1 z) := by
  have e := tree_child z.card
  rw [childStar,star_card] at e
  exact e

lemma tree_root (s : Trunk.Side) : TreeSize (rootOrder s) (rootTable s) := by
  have e := tree_sprout (α:=Trunk.Star) (rooted 1) starOrder tree_rooted_one (posStars s).toList
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.coe_toList] at e
  exact e

end D7.Zero
end

-- Original module D7.PeelProbe
/-!
# Reading the largest variable by changing one coordinate

All coordinates are one except for a single coordinate k, which is
raised to two. A tree of order n responds by exactly one at k = n
and has zero response for k > n. This avoids an assumption about
coefficients of products after terms have been collected.
-/

noncomputable section
namespace D7.Zero
open D7.Cuts D7.Trunk

def unitU : PolyU →+* ℤ := MvPolynomial.eval (fun _ => 1)
def raised (k : ℕ) : PolyU →+* ℤ := MvPolynomial.eval (fun i => if i = k then 2 else 1)

@[simp] lemma unit_x₁ : unitU x₁ = 1 := MvPolynomial.eval_X _

lemma raised_x₁ {k : ℕ} (h : 1 < k) : raised k x₁ = 1 := by
  simp [raised,x₁,h.ne]

lemma table_sum (f : PolyU →+* ℤ) (s : Table) :
    f (U s) = (s.map fun x => f (Power.term (close x))).sum := by
  simp [U, Power.encode, data, map_list_sum, Function.comp_def]

lemma unit_table (s : Table) : unitU (U s) = s.length := by
  rw [table_sum]
  have e (p : Part) : unitU (Power.term p) = 1 := by
    simp [unitU,Power.term,map_multiset_prod]
  simp [e,List.map_const']

lemma closed_index {x : Record} {n k : ℕ} (h : Fits n x) (hn : n ≤ k) (i : ℕ)
    (hi : i ∈ x.closed) : i < k := by
  have hp := h.1
  have he := Multiset.le_sum_of_mem hi
  omega

lemma raised_closed {x : Record} {n k : ℕ} (h : Fits n x) (hn : n ≤ k) :
    raised k (Power.term x.closed) = 1 := by
  rw [Power.term,map_multiset_prod,Multiset.map_map]
  have eq : x.closed.map (raised k ∘ MvPolynomial.X) = x.closed.map (fun _ => (1:ℤ)) := by
    apply Multiset.map_congr rfl
    intro i hi
    simp [raised,(closed_index h hn i hi).ne]
  rw [eq,Multiset.prod_map_one]

lemma raised_record {x : Record} {n k : ℕ} (h : Fits n x) (hn : n ≤ k) :
    raised k (Power.term (close x)) = 1 + (if n=k then 1 else 0) * fullMark x := by
  have hc : Power.term (close x) = MvPolynomial.X (x.extra+1) * Power.term x.closed := by
    simp [Power.term,close]
  rw [hc,map_mul,raised_closed h hn,mul_one]
  have he := h.1
  by_cases hx : x.closed = 0
  · rw [hx,Multiset.sum_zero,add_zero] at he
    by_cases eq : n=k <;> norm_num [raised,fullMark,hx,he,eq]
  obtain ⟨i,hi⟩ := Multiset.exists_mem_of_ne_zero hx
  have hi' := h.2 i hi
  have le := Multiset.le_sum_of_mem hi
  have ne : x.extra+1 ≠ k := by omega
  simp [raised,fullMark,hx,ne]

lemma raised_table {s : Table} {n k : ℕ} (h : TreeSize n s) (hn : n ≤ k) :
    raised k (U s) = unitU (U s) + if n=k then 1 else 0 := by
  rw [table_sum, unit_table]
  have e : s.map (fun x => raised k (Power.term (close x))) =
      s.map fun x => 1 + (if n=k then 1 else 0) * fullMark x :=
    List.map_congr_left fun x hx => raised_record (h.fits x hx) hn
  rw [e,List.sum_map_add,List.sum_map_mul_left,h.full,mul_one]
  simp [List.map_const']

lemma unit_size {s : Table} {n : ℕ} (h : TreeSize n s) : unitU (U s) = 2^(n-1) := by
  rw [unit_table,h.number]
  simp

def terminalCount (s : Trunk.Side) := ((posStars s).map Multiset.card).sum

lemma root_order (s : Trunk.Side) :
    rootOrder s = 1 + (posStars s).card + terminalCount s := by
  rw [rootOrder,terminalCount]
  have e (m : Limb) : (m.map starOrder).sum = m.card + (m.map Multiset.card).sum := by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons z m ih =>
      rw [Multiset.map_cons,Multiset.sum_cons,ih,starOrder,Multiset.card_cons,
        Multiset.map_cons,Multiset.sum_cons]
      omega
  rw [e,add_assoc]

lemma unit_without (s : Trunk.Side) : unitU (withoutRoot s) = 2^(terminalCount s) := by
  have e (m : Limb) :
      unitU ((m.map fun z : Trunk.Star => U (rooted 1 z)).prod) =
        2^((m.map Multiset.card).sum) := by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons z m ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul, ih, unit_size (tree_rooted_one z),
        Multiset.map_cons, Multiset.sum_cons, pow_add,starOrder]
      simp
  exact e _

lemma raised_without (s : Trunk.Side) {k : ℕ} (hk : rootOrder s ≤ k) :
    raised k (withoutRoot s) = unitU (withoutRoot s) := by
  rw [withoutRoot,map_multiset_prod,map_multiset_prod,Multiset.map_map,Multiset.map_map]
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro z hz
  have l := Multiset.le_sum_of_mem (Multiset.mem_map.mpr ⟨z,hz,rfl⟩ :
    starOrder z ∈ (posStars s).map starOrder)
  have h : starOrder z < k := by unfold rootOrder at hk; omega
  exact (raised_table (tree_rooted_one z) h.le).trans (by rw [ite_eq_right h.ne,add_zero]; rfl)

end D7.Zero
end
