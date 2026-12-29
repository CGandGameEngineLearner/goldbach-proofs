import Mathlib

section
/- Coordinate conventions from the Goldbach Langlands Bridges problem
   ComplementaryPairMultiplicativeStabilizer, after Jihao Liu, Global Langlands
   functoriality over function fields, liuxiv 2612.0205v1, Theorem 35.11(2),
   pp. 1917–1921. https://jihaoliu.org/abs/2612.0205v1/ -/

namespace CPMS
abbrev I := Fin 56
abbrev H := Fin 8 → ℤ
abbrev M (k : Type) := Matrix I I k
abbrev R (k : Type) [CommRing k] := MvPolynomial (I × I) k

def dot (x y : H) : ℤ := ∑ i, x i * y i
def rt (x : H) : Prop := dot x x = 8 ∧
  ((∀ i, Even (x i)) ∨ ((∀ i, Odd (x i)) ∧ 4 ∣ ∑ i, x i))
def levi (x : H) : Prop := rt x ∧ x 6 + x 7 = 0
def theta : H := ![0,0,0,0,0,0,2,2]
def d : H := ![0,0,0,0,0,-2,2,0]
def canonical (i : I) : H :=
  match i.val with
  | 0 => ![0,0,0,0,0,-2,2,0]
  | 1 => ![-2,0,0,0,0,0,2,0]
  | 2 => ![-1,-1,-1,-1,-1,-1,1,1]
  | 3 => ![-1,-1,-1,1,1,-1,1,1]
  | 4 => ![-1,-1,1,-1,1,-1,1,1]
  | 5 => ![-1,-1,1,1,-1,-1,1,1]
  | 6 => ![-1,1,-1,-1,1,-1,1,1]
  | 7 => ![-1,1,-1,1,-1,-1,1,1]
  | 8 => ![-1,1,1,-1,-1,-1,1,1]
  | 9 => ![-1,1,1,1,1,-1,1,1]
  | 10 => ![0,-2,0,0,0,0,2,0]
  | 11 => ![0,0,-2,0,0,0,2,0]
  | 12 => ![0,0,0,-2,0,0,2,0]
  | 13 => ![0,0,0,0,-2,0,2,0]
  | 14 => ![0,0,0,0,0,-2,0,2]
  | 15 => ![0,0,0,0,2,0,2,0]
  | 16 => ![0,0,0,2,0,0,2,0]
  | 17 => ![0,0,2,0,0,0,2,0]
  | 18 => ![0,2,0,0,0,0,2,0]
  | 19 => ![1,-1,-1,-1,1,-1,1,1]
  | 20 => ![1,-1,-1,1,-1,-1,1,1]
  | 21 => ![1,-1,1,-1,-1,-1,1,1]
  | 22 => ![1,-1,1,1,1,-1,1,1]
  | 23 => ![1,1,-1,-1,-1,-1,1,1]
  | 24 => ![1,1,-1,1,1,-1,1,1]
  | 25 => ![1,1,1,-1,1,-1,1,1]
  | 26 => ![1,1,1,1,-1,-1,1,1]
  | 27 => ![2,0,0,0,0,0,2,0]
  | 28 => ![-2,0,0,0,0,0,0,2]
  | 29 => ![-1,-1,-1,-1,1,1,1,1]
  | 30 => ![-1,-1,-1,1,-1,1,1,1]
  | 31 => ![-1,-1,1,-1,-1,1,1,1]
  | 32 => ![-1,-1,1,1,1,1,1,1]
  | 33 => ![-1,1,-1,-1,-1,1,1,1]
  | 34 => ![-1,1,-1,1,1,1,1,1]
  | 35 => ![-1,1,1,-1,1,1,1,1]
  | 36 => ![-1,1,1,1,-1,1,1,1]
  | 37 => ![0,-2,0,0,0,0,0,2]
  | 38 => ![0,0,-2,0,0,0,0,2]
  | 39 => ![0,0,0,-2,0,0,0,2]
  | 40 => ![0,0,0,0,-2,0,0,2]
  | 41 => ![0,0,0,0,0,2,2,0]
  | 42 => ![0,0,0,0,2,0,0,2]
  | 43 => ![0,0,0,2,0,0,0,2]
  | 44 => ![0,0,2,0,0,0,0,2]
  | 45 => ![0,2,0,0,0,0,0,2]
  | 46 => ![1,-1,-1,-1,-1,1,1,1]
  | 47 => ![1,-1,-1,1,1,1,1,1]
  | 48 => ![1,-1,1,-1,1,1,1,1]
  | 49 => ![1,-1,1,1,-1,1,1,1]
  | 50 => ![1,1,-1,-1,1,1,1,1]
  | 51 => ![1,1,-1,1,-1,1,1,1]
  | 52 => ![1,1,1,-1,-1,1,1,1]
  | 53 => ![1,1,1,1,1,1,1,1]
  | 54 => ![2,0,0,0,0,0,0,2]
  | _ => ![0,0,0,0,0,2,0,2]

def coord {k : Type} (g : M k) (p : I × I) : k := g p.1 p.2

noncomputable section
open scoped Classical
variable (k : Type) [Field k] (a : I → H)
def w (i : I) : k := if a i = d ∨ a i = theta - d then 1 else 0
def X (r : H) (s : k) : M k :=
  1 + Matrix.of (fun i j => if a i = a j + r then s else 0)
def G : Submonoid (M k) :=
  Submonoid.closure {g : M k | ∃ r : H, levi r ∧ ∃ s : k, g = X k a r s}
def J : Ideal (R k) := ⨅ g : ↥(G k a), RingHom.ker (MvPolynomial.eval (coord g.val))
def u (i : I) : R k := ∑ j : I, (MvPolynomial.X (i,j) : R k) * MvPolynomial.C (w k a j)
def A : Ideal (R k) := J k a ⊔ Ideal.span (Set.range fun i => u k a i - MvPolynomial.C (w k a i))
def B : Ideal (R k) := J k a ⊔ Ideal.span (Set.range fun p : I × I =>
  u k a p.1 * MvPolynomial.C (w k a p.2) - u k a p.2 * MvPolynomial.C (w k a p.1))
def tang (C : Ideal (R k)) : Submodule k (M k) := Submodule.span k {Y : M k | ∀ f ∈ C,
  (∑ p : I × I, MvPolynomial.eval (coord (1 : M k)) (MvPolynomial.pderiv p f) *
    coord Y p) = 0}
def pt {S : Type} [CommRing S] [Algebra k S] (C : Ideal (R k)) (g : M S) : Prop :=
  ∀ f ∈ C, MvPolynomial.eval₂Hom (algebraMap k S) (coord g) f = 0
def tor {S : Type} [CommRing S] (r : H) (z : S) : M S := Matrix.diagonal
  (fun i => if dot r (a i) = 0 then 1 else z)
end
end CPMS
end

section
noncomputable section
open MvPolynomial
namespace CPMS
variable {k : Type} [Field k]

def D (Y : M k) (f : R k) : k :=
  ∑ p : I × I, MvPolynomial.eval (coord (1 : M k)) (pderiv p f) * coord Y p

theorem D_C (Y : M k) (b : k) : D Y (C b) = 0 := by
  simp [D]

theorem D_X (Y : M k) (p : I × I) : D Y (MvPolynomial.X p) = coord Y p := by
  classical
  simp [D, pderiv_X, Pi.single_apply]

theorem D_add (Y : M k) (f g : R k) : D Y (f + g) = D Y f + D Y g := by
  simp [D, add_mul, Finset.sum_add_distrib]

theorem D_sub (Y : M k) (f g : R k) : D Y (f - g) = D Y f - D Y g := by
  simp [D, sub_mul, Finset.sum_sub_distrib]

theorem D_mul (Y : M k) (f g : R k) :
    D Y (f * g) = D Y f * eval (coord (1 : M k)) g + eval (coord (1 : M k)) f * D Y g := by
  simp only [D, pderiv_mul, map_add, map_mul, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intros
  ring

theorem D_sum {ι : Type} (Y : M k) (s : Finset ι) (f : ι → R k) :
    D Y (∑ i ∈ s, f i) = ∑ i ∈ s, D Y (f i) := by
  simp only [D, map_sum, Finset.sum_mul]
  exact Finset.sum_comm

theorem D_mem {C : Ideal (R k)} {Y : M k} {f : R k}
    (h : Y ∈ tang k C) (hf : f ∈ C) : D Y f = 0 := by
  induction h using Submodule.span_induction with
  | mem y hy => exact hy f hf
  | zero => simp [D, coord]
  | add y z _ _ hy hz =>
    rw [show D (y + z) f = D y f + D z f by
      simp only [D, coord, Matrix.add_apply, mul_add, Finset.sum_add_distrib]]
    rw [hy, hz, add_zero]
  | smul b y _ hy =>
    rw [show D (b • y) f = b * D y f by
      simp only [D, coord, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intros
      ring]
    rw [hy, mul_zero]

theorem mem_tang {C : Ideal (R k)} {Y : M k}
    (h : ∀ f ∈ C, D Y f = 0) : Y ∈ tang k C :=
  Submodule.subset_span h

theorem mem_J {a : I → H} {f : R k} :
    f ∈ J k a ↔ ∀ g ∈ G k a, eval (coord g) f = 0 := by
  simp [J, RingHom.mem_ker]

end CPMS
end
end

section
namespace CPMS

def lattice (x : H) : Prop :=
  (4 ∣ ∑ i, x i) ∧ ((∀ i, Even (x i)) ∨ (∀ i, Odd (x i)))

lemma lattice_of_rt {x : H} (hx : rt x) : lattice x := by
  rcases hx with ⟨hn,he | ⟨ho,hs⟩⟩
  · refine ⟨?_, Or.inl he⟩
    have hm : 8 ∣ ∑ i, (x i * x i - 2 * x i) := by
      apply Finset.dvd_sum
      intro i _
      obtain ⟨a, ha⟩ := he i
      have he' : 2 ∣ a * (a - 1) := by
        rcases (show 2 ∣ a ∨ 2 ∣ a - 1 by omega) with h|h
        · exact dvd_mul_of_dvd_left h _
        · exact dvd_mul_of_dvd_right h _
      obtain ⟨b, hb⟩ := he'
      exact ⟨b, by rw [ha]; linear_combination 4 * hb⟩
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hm
    change dot x x = 8 at hn
    change 8 ∣ dot x x - 2 * ∑ i, x i at hm
    omega
  · exact ⟨hs, Or.inr ho⟩

lemma lattice_add {x y : H} (hx : lattice x) (hy : lattice y) : lattice (x + y) := by
  refine ⟨by simpa only [Pi.add_apply, Finset.sum_add_distrib] using dvd_add hx.1 hy.1, ?_⟩
  rcases hx.2 with ex|ox <;> rcases hy.2 with ey|oy
  · exact Or.inl fun i => (ex i).add (ey i)
  · exact Or.inr fun i => (ex i).add_odd (oy i)
  · exact Or.inr fun i => (ox i).add_even (ey i)
  · exact Or.inl fun i => (ox i).add_odd (oy i)

lemma lattice_neg {x : H} (h : lattice x) : lattice (-x) := by
  refine ⟨by simpa only [Pi.neg_apply, Finset.sum_neg_distrib, dvd_neg] using h.1, ?_⟩
  exact h.2.imp (fun h i => (h i).neg) (fun h i => (h i).neg)

lemma lattice_rt {x : H} (h : lattice x) (hn : dot x x = 8) : rt x :=
  ⟨hn, h.2.imp_right fun ho => ⟨ho, h.1⟩⟩

lemma lattice_uniform {x : H} (hx : lattice x) : ∃ a : ℤ, ∀ i, 2 ∣ x i - a := by
  rcases hx.2 with h|h
  · exact ⟨0, fun i => by simpa using even_iff_two_dvd.mp (h i)⟩
  · refine ⟨1, fun i => ?_⟩
    obtain ⟨a, ha⟩ := h i
    omega

lemma dot_dvd {x y : H} (hx : lattice x) (hy : lattice y) : 4 ∣ dot x y := by
  obtain ⟨a, ha⟩ := lattice_uniform hx
  obtain ⟨b, hb⟩ := lattice_uniform hy
  have h : 4 ∣ ∑ i, (x i * y i - a * y i - b * x i + a * b) := by
    apply Finset.dvd_sum
    intro i _
    have : (2 : ℤ) * 2 ∣ (x i - a) * (y i - b) := mul_dvd_mul (ha i) (hb i)
    convert this using 1 <;> ring
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at h
  have hx' := dvd_mul_of_dvd_right hx.1 b
  have hy' := dvd_mul_of_dvd_right hy.1 a
  have hab : 4 ∣ a * (8 * b) := ⟨2 * a * b, by ring⟩
  unfold dot
  omega

lemma dot_comm (x y : H) : dot x y = dot y x := by
  simp only [dot, mul_comm]

lemma dot_add (x y z : H) : dot x (y+z) = dot x y + dot x z := by
  simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma dot_sub (x y z : H) : dot x (y-z) = dot x y - dot x z := by
  simp only [dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma dot_neg (x y : H) : dot x (-y) = -dot x y := by
  simp only [dot, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

lemma dot_add_self (x y : H) : dot (x+y) (x+y) = dot x x + dot y y + 2 * dot x y := by
  rw [dot_add, dot_comm (x+y), dot_add, dot_comm (x+y), dot_add, dot_comm y x]
  ring

lemma dot_sub_self (x y : H) : dot (x-y) (x-y) = dot x x + dot y y - 2 * dot x y := by
  rw [dot_sub, dot_comm (x-y), dot_sub, dot_comm (x-y), dot_sub, dot_comm y x]
  ring

lemma dot_neg_self (x : H) : dot (-x) (-x) = dot x x := by
  rw [dot_neg, dot_comm, dot_neg, neg_neg]

lemma levi_neg {r : H} (hr : levi r) : levi (-r) := by
  refine ⟨lattice_rt (lattice_neg (lattice_of_rt hr.1)) ((dot_neg_self _).trans hr.1.1), ?_⟩
  simp only [Pi.neg_apply, ← neg_add, hr.2, neg_zero]

lemma norm_pos {x : H} (h : x 6 + x 7 = 2) : 0 < dot x x := by
  unfold dot
  refine Finset.sum_pos' (fun i _ => mul_self_nonneg _) ?_
  by_cases hh : x 6 = 0
  · exact ⟨7, Finset.mem_univ _, mul_self_pos.mpr (by omega)⟩
  · exact ⟨6, Finset.mem_univ _, mul_self_pos.mpr hh⟩

lemma pairing {x r : H} (hx : rt x) (ht : x 6 + x 7 = 2) (hr : levi r) :
    dot r x = -4 ∨ dot r x = 0 ∨ dot r x = 4 := by
  have h₁ := norm_pos (x := x+r) (by simp only [Pi.add_apply]; have := hr.2; omega)
  have h₂ := norm_pos (x := x-r) (by simp only [Pi.sub_apply]; have := hr.2; omega)
  rw [dot_add_self, hx.1, hr.1.1, dot_comm x r] at h₁
  rw [dot_sub_self, hx.1, hr.1.1, dot_comm x r] at h₂
  have := dot_dvd (lattice_of_rt hr.1) (lattice_of_rt hx)
  omega

end CPMS
end

section
/- Package the claims so that a single reindexing argument transports
   the canonical ordering to any ordering in the statement. -/

namespace CPMS

def TorusResult (k : Type) [Field k] (a : I → H) : Prop :=
  ∀ r : H, levi r → dot r d = 4 →
    let Y : M k := Matrix.diagonal (fun i => if dot r (a i) = 0 then 0 else 1)
    Y ∈ tang k (B k a) ∧ Y ∉ tang k (A k a) ∧ Y * Y = Y ∧
      (∀ (S : Type) [CommRing S] [Algebra k S], ∀ g : M S,
        pt k (B k a) g ↔ ∃! p : S × M S,
          p.1 ^ 2 = 1 ∧ pt k (A k a) p.2 ∧ tor a r p.1 * p.2 = g)

def Result (k : Type) [Field k] (a : I → H) : Prop :=
  (B k a).radical = A k a ∧
  ringKrullDim (R k ⧸ A k a) = (↑(78 : ENat) : WithBot ENat) ∧
  Module.finrank k ↥(tang k (A k a)) = 78 ∧
  TorusResult k a

end CPMS
end

section
namespace CPMS

set_option maxHeartbeats 4000000 in
theorem canonical_rev (i : I) : canonical i.rev = theta - canonical i := by
  revert i
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem canonical_injective : Function.Injective canonical := by
  have h : ∀ i j : I, canonical i = canonical j → i = j := by decide +kernel
  exact fun i j => h i j

set_option maxHeartbeats 4000000 in
theorem canonical_weight (i : I) :
    rt (canonical i) ∧ canonical i 6 + canonical i 7 = 2 := by
  change (dot (canonical i) (canonical i) = 8 ∧
    ((∀ j, Even (canonical i j)) ∨ ((∀ j, Odd (canonical i j)) ∧ 4 ∣ ∑ j, canonical i j))) ∧ _
  revert i
  decide +kernel

theorem levi_sub_iff (i j : I) :
    levi (canonical i - canonical j) ↔ dot (canonical i) (canonical j) = 4 := by
  obtain ⟨hi, hti⟩ := canonical_weight i
  obtain ⟨hj, htj⟩ := canonical_weight j
  constructor
  · intro h
    have hn := h.1.1
    rw [dot_sub_self, hi.1, hj.1] at hn
    omega
  · intro h
    refine ⟨lattice_rt (by
      rw [sub_eq_add_neg]
      exact lattice_add (lattice_of_rt hi) (lattice_neg (lattice_of_rt hj))) ?_, ?_⟩
    · rw [dot_sub_self, hi.1, hj.1, h]
      norm_num
    · simp only [Pi.sub_apply]
      omega

theorem canonical_d : canonical 0 = d := by decide +kernel

theorem canonical_alt : canonical 55 = theta - d :=
  (canonical_rev 0).trans (congrArg (theta - ·) canonical_d)

private def epair (i : Fin 6) (b c : Bool) : H :=
  fun j => if j.val = i.val then (if b then 2 else -2)
    else if j.val = (if c then 6 else 7) then 2 else 0

private def sgn (a : Bool) : ℤ := if a then 1 else -1

private def opair (b c e f g h : Bool) : H :=
  ![sgn b, sgn c, sgn e, sgn f, sgn g, sgn h, 1, 1]

set_option maxHeartbeats 8000000 in
private theorem even_lookup : ∀ (i : Fin 6) (b c : Bool), ∃ j : I, canonical j = epair i b c := by
  decide +kernel

set_option maxHeartbeats 8000000 in
private theorem odd_lookup : ∀ b c e f g h : Bool,
    (4 ∣ ∑ i, opair b c e f g h i) → ∃ j : I, canonical j = opair b c e f g h := by
  decide +kernel

private theorem odd_range {x : H} (hx : dot x x = 8) (ho : ∀ i, Odd (x i))
    (hs : 4 ∣ ∑ i, x i) (ht : x 6 + x 7 = 2) : x ∈ Set.range canonical := by
  have hk : ∀ i, x i = 1 ∨ x i = -1 := by
    have hle : ∀ i ∈ (Finset.univ : Finset (Fin 8)), (1 : ℤ) ≤ x i * x i := by
      intro i _
      obtain ⟨m, hm⟩ := ho i
      have h : 0 < x i * x i := mul_self_pos.mpr (by omega)
      omega
    have he := (Finset.sum_eq_sum_iff_of_le hle).mp (by simpa [dot] using hx.symm)
    intro i
    have h := he i (Finset.mem_univ _)
    have h0 : (x i - 1) * (x i + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp h0 with h1|h1 <;> omega
  have hb : ∀ i, ∃ b, x i = sgn b := by
    intro i
    rcases hk i with h|h
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  choose u hu using hb
  have h6 := hk 6
  have h7 := hk 7
  have he : x = opair (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) := by
    funext i
    fin_cases i
    · exact hu 0
    · exact hu 1
    · exact hu 2
    · exact hu 3
    · exact hu 4
    · exact hu 5
    · exact (show x 6 = 1 by omega)
    · exact (show x 7 = 1 by omega)
  rw [he] at hs ⊢
  exact odd_lookup _ _ _ _ _ _ hs

private theorem even_range {x : H} (hx : dot x x = 8) (he : ∀ i, Even (x i))
    (ht : x 6 + x 7 = 2) : x ∈ Set.range canonical := by
  let y (i : Fin 6) := x i.castSucc.castSucc
  have hsum : (∑ i, y i * y i) + x 6 * x 6 + x 7 * x 7 = 8 := by
    unfold dot at hx
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hx
    exact hx
  have hpos : 0 ≤ ∑ i, y i * y i := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h67 : (x 6 = 2 ∧ x 7 = 0) ∨ (x 6 = 0 ∧ x 7 = 2) := by
    obtain ⟨a, ha⟩ := he 6
    have hlo : -1 ≤ x 6 := by
      by_contra! h
      have : 4 ≤ x 7 := by omega
      nlinarith
    have hhi : x 6 ≤ 3 := by
      by_contra! h
      have : 4 ≤ x 6 := by omega
      nlinarith [mul_self_nonneg (x 7)]
    omega
  have hsy : ∑ i, y i * y i = 4 := by
    rcases h67 with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] at hsum <;> omega
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ i, y i * y i ≠ 0 by omega)
  have hlo : 4 ≤ y i * y i := by
    obtain ⟨b, hb⟩ := he i.castSucc.castSucc
    change y i = b + b at hb
    rcases (show y i ≤ -2 ∨ 2 ≤ y i by
      have h0 : y i ≠ 0 := left_ne_zero_of_mul hi
      omega) with h|h <;> nlinarith
  have hle : ∀ j ∈ (Finset.univ : Finset (Fin 6)), (if i = j then (4 : ℤ) else 0) ≤ y j * y j := by
    intro j _
    split
    · subst j
      exact hlo
    · exact mul_self_nonneg _
  have hh := (Finset.sum_eq_sum_iff_of_le hle).mp (by simpa using hsy.symm)
  have hv : y i = 2 ∨ y i = -2 := by
    have hsq : 4 = y i * y i := by simpa using hh i (Finset.mem_univ _)
    have h0 : (y i - 2) * (y i + 2) = 0 := by nlinarith
    rcases mul_eq_zero.mp h0 with h1|h1 <;> omega
  obtain ⟨b, hb⟩ : ∃ b : Bool, y i = (if b then 2 else -2) := by
    rcases hv with h|h
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  obtain ⟨c, hc⟩ : ∃ c : Bool, x 6 = (if c then 2 else 0) ∧ x 7 = (if c then 0 else 2) := by
    rcases h67 with h|h
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  have heq : x = epair i b c := by
    funext j
    by_cases hl : j.val < 6
    · let q : Fin 6 := ⟨j.val,hl⟩
      have hy : y q = x j := rfl
      rw [← hy, epair]
      split
      · rename_i h
        exact (congrArg y (show q = i from Fin.ext h)).trans hb
      · rename_i h
        have hq : i ≠ q := fun hi => h (congrArg Fin.val hi.symm)
        have h0 : 0 = y q * y q := by simpa [hq] using hh q (Finset.mem_univ _)
        rw [ite_eq_right (by split <;> omega)]
        exact mul_self_eq_zero.mp h0.symm
    · have h6 : i.val ≠ 6 := by omega
      have h7 : i.val ≠ 7 := by omega
      rcases (show j = 6 ∨ j = 7 by omega) with rfl|rfl <;>
        cases c <;> simp [epair, Ne.symm h6, Ne.symm h7, hc.1, hc.2]
  rw [heq]
  exact even_lookup _ _ _

theorem canonical_range (x : H) :
    x ∈ Set.range canonical ↔ rt x ∧ x 6 + x 7 = 2 := by
  constructor
  · rintro ⟨i,rfl⟩
    exact canonical_weight i
  · rintro ⟨⟨h,h'|⟨h',hs⟩⟩,ht⟩
    · exact even_range h h' ht
    · exact odd_range h h' hs ht


theorem shift_iff {r : H} (hr : levi r) (j : I) :
    canonical j + r ∈ Set.range canonical ↔ dot r (canonical j) = -4 := by
  obtain ⟨hj, ht⟩ := canonical_weight j
  have ht' : (canonical j + r) 6 + (canonical j + r) 7 = 2 := by
    simp only [Pi.add_apply]
    have := hr.2
    omega
  rw [canonical_range, and_iff_left ht']
  constructor
  · intro h
    have hx := h.1
    rw [dot_add_self, hj.1, hr.1.1, dot_comm _ r] at hx
    omega
  · intro h
    refine lattice_rt (lattice_add (lattice_of_rt hj) (lattice_of_rt hr.1)) ?_
    rw [dot_add_self, hj.1, hr.1.1, dot_comm _ r, h]
    norm_num

theorem shifted_dot {r : H} (hr : levi r) {i j : I}
    (h : canonical i = canonical j + r) :
    dot r (canonical i) = 4 ∧ dot r (canonical j) = -4 := by
  have hd := (shift_iff hr j).mp ⟨i,h⟩
  exact ⟨by rw [h, dot_add, hd, hr.1.1]; decide, hd⟩

theorem canonical_pairing {r : H} (hr : levi r) (i : I) :
    dot r (canonical i) = -4 ∨ dot r (canonical i) = 0 ∨ dot r (canonical i) = 4 :=
  pairing (canonical_weight i).1 (canonical_weight i).2 hr

theorem dot_rev {r : H} (hr : levi r) (i : I) :
    dot r (canonical i.rev) = - dot r (canonical i) := by
  have hz : dot r theta = 0 := by
    have := hr.2
    norm_num [dot,theta,Fin.sum_univ_succ]
    omega
  rw [canonical_rev, dot_sub, hz, zero_sub]

theorem shift_back {r : H} (hr : levi r) {i : I} (h : dot r (canonical i) = 4) :
    ∃ j, canonical i = canonical j + r := by
  obtain ⟨j, hj⟩ := (shift_iff (levi_neg hr) i).mpr (by
    rw [dot_comm, dot_neg, dot_comm, h])
  exact ⟨j, by rw [hj, neg_add_cancel_right]⟩

theorem w_val (k : Type) [Field k] (i : I) :
    w k canonical i = if i = 0 ∨ i = 55 then 1 else 0 := by
  unfold w
  rw [← canonical_alt, ← canonical_d]
  simp only [canonical_injective.eq_iff]

end CPMS
end

section
noncomputable section
namespace CPMS

def adj {k : Type} (g : M k) : M k := Matrix.of fun i j => g j.rev i.rev

theorem adj_adj {k : Type} (g : M k) : adj (adj g) = g := by
  ext i j
  simp [adj]

variable {k : Type} [Field k]

theorem adj_one : adj (1 : M k) = 1 := by
  ext i j
  simp [adj, Matrix.one_apply, eq_comm]

theorem adj_mul_rev (g h : M k) : adj (g * h) = adj h * adj g := by
  ext i j
  change (g * h) j.rev i.rev = _
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Fintype.sum_equiv (Fin.revPerm : Equiv.Perm I) _ _ ?_
  intro l
  simp [adj, mul_comm]

theorem shifted_rev (r : H) (i j : I) :
    canonical j.rev = canonical i.rev + r ↔ canonical i = canonical j + r := by
  rw [canonical_rev, canonical_rev]
  constructor
  · intro h
    have hx := congrArg (fun t => theta - t) h
    simp only [sub_sub_cancel] at hx
    rw [hx]
    abel
  · intro h
    rw [h]
    abel

theorem adj_X (k : Type) [Field k] (r : H) (s : k) :
    adj (X k canonical r s) = X k canonical r s := by
  ext i j
  simp only [adj, X, Matrix.of_apply, Matrix.add_apply, shifted_rev]
  rw [show (1 : M k) j.rev i.rev = (1 : M k) i j from
    congrArg (fun g : M k => g i j) adj_one]

theorem X_mem {a : I → H} {r : H} (hr : levi r) (s : k) :
    X k a r s ∈ G k a :=
  Submonoid.subset_closure ⟨r,hr,s,rfl⟩

theorem adj_mem {g : M k} (hg : g ∈ G k canonical) : adj g ∈ G k canonical := by
  induction hg using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨r,hr,s,rfl⟩ := hx
    rw [adj_X]
    exact X_mem hr s
  | one => rw [adj_one]; exact one_mem _
  | mul x y _ _ hx hy =>
    rw [adj_mul_rev]
    exact mul_mem hy hx

variable [CharP k 2]

theorem X_sq {r : H} (hr : levi r) (s : k) :
    X k canonical r s * X k canonical r s = 1 := by
  let N : M k := Matrix.of fun i j => if canonical i = canonical j + r then s else 0
  have hn : N * N = 0 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro l _
    by_cases h : canonical i = canonical l + r
    · have h' : canonical l ≠ canonical j + r := by
        intro he
        have ha := (shifted_dot hr h).2
        have hb := (shifted_dot hr he).1
        omega
      simp [N, h']
    · simp [N, h]
  have hz : N + N = 0 := by
    ext i j
    exact CharTwo.add_self_eq_zero (N i j)
  change (1 + N) * (1 + N) = 1
  rw [add_mul, one_mul, mul_add, mul_one, hn, add_zero, add_assoc, hz, add_zero]

theorem mul_adj {g : M k} (hg : g ∈ G k canonical) :
    g * adj g = 1 := by
  induction hg using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨r,hr,s,rfl⟩ := hx
    rw [adj_X]
    exact X_sq hr s
  | one => rw [adj_one, one_mul]
  | mul x y _ _ hx hy =>
    rw [adj_mul_rev, mul_assoc, ← mul_assoc y (adj y), hy, one_mul, hx]

theorem adj_mul {g : M k} (hg : g ∈ G k canonical) :
    adj g * g = 1 := by
  simpa only [adj_adj] using mul_adj (adj_mem hg)

end CPMS
end
end

section
noncomputable section
namespace CPMS
open MvPolynomial
variable {k : Type} [Field k]

def P : M (R k) := Matrix.of fun i j => MvPolynomial.X (i,j)
def matC (g : M k) : M (R k) := Matrix.of fun i j => C (g i j)
def EMat (g : M k) (F : M (R k)) : M k :=
  Matrix.of fun i j => eval (coord g) (F i j)
def DMat (Y : M k) (F : M (R k)) : M k :=
  Matrix.of fun i j => D Y (F i j)

theorem EMat_mul (g : M k) (F T : M (R k)) :
    EMat g (F * T) = EMat g F * EMat g T := by
  ext i j
  simp only [EMat, Matrix.of_apply, Matrix.mul_apply, map_sum, map_mul]

theorem EMat_P (g : M k) : EMat g P = g := by
  ext i j
  simp only [EMat, P, Matrix.of_apply, eval_X, coord]

theorem EMat_matC (g h : M k) : EMat g (matC h) = h := by
  ext i j
  simp only [EMat, matC, Matrix.of_apply, eval_C]

theorem EMat_adj (g : M k) (F : M (R k)) : EMat g (adj F) = adj (EMat g F) := rfl

theorem DMat_mul (Y : M k) (F T : M (R k)) :
    DMat Y (F * T) = DMat Y F * EMat 1 T + EMat 1 F * DMat Y T := by
  ext i j
  simp only [DMat, EMat, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply,
    D_sum, D_mul, Finset.sum_add_distrib]

theorem DMat_P (Y : M k) : DMat Y P = Y := by
  ext i j
  simp only [DMat, P, Matrix.of_apply, D_X, coord]

theorem DMat_matC (Y g : M k) : DMat Y (matC g) = 0 := by
  ext i j
  simp only [DMat, matC, Matrix.of_apply, D_C, Matrix.zero_apply]

theorem DMat_adj (Y : M k) (F : M (R k)) : DMat Y (adj F) = adj (DMat Y F) := by
  ext i j
  simp only [DMat, adj, Matrix.of_apply]

theorem hm_eval_comp (g : M k) (F : M (R k)) (f : R k) :
    eval (coord g) (aeval (coord F) f) = eval (coord (EMat g F)) f := by
  rw [aeval_eq_bind₁]
  exact aeval_bind₁ _ _ _

variable [CharP k 2]

theorem paired_identity_poly (i j : I) :
    ((P : M (R k)) * adj (P : M (R k))) i j - C ((1 : M k) i j) ∈ J k canonical := by
  apply mem_J.mpr
  intro g hg
  rw [map_sub, eval_C, sub_eq_zero]
  change EMat g ((P : M (R k)) * adj (P : M (R k))) i j = _
  rw [EMat_mul, EMat_adj, EMat_P, mul_adj hg]

set_option maxRecDepth 4000 in
theorem adj_of_mem_tang {Y : M k} (h : Y ∈ tang k (A k canonical)) : adj Y = Y := by
  ext i j
  have hf : ((P : M (R k)) * adj (P : M (R k))) i j - C ((1 : M k) i j) ∈ A k canonical :=
    (le_sup_left : J k canonical ≤ A k canonical) (paired_identity_poly i j)
  have hd := D_mem h hf
  rw [D_sub, D_C, sub_zero] at hd
  change DMat Y ((P : M (R k)) * adj (P : M (R k))) i j = 0 at hd
  rw [DMat_mul, DMat_adj, DMat_P, EMat_adj, EMat_P, adj_one, one_mul,
    mul_one, Matrix.add_apply] at hd
  exact (CharTwo.add_eq_zero.mp hd).symm

end CPMS
end
end

section
noncomputable section
namespace CPMS
open MvPolynomial
variable {k : Type} [Field k]

theorem J_le_A (k : Type) [Field k] (a : I → H) : J k a ≤ A k a := le_sup_left

theorem mem_A_w (k : Type) [Field k] (a : I → H) (i : I) :
    u k a i - C (w k a i) ∈ A k a :=
  (show Ideal.span _ ≤ A k a from le_sup_right)
    (Ideal.subset_span (Set.mem_range_self i))

theorem D_u (Y : M k) (a : I → H) (i : I) :
    D Y (u k a i) = Y.mulVec (w k a) i := by
  simp only [u, D_sum, D_mul, D_X, D_C, mul_zero, add_zero, eval_C]
  rfl

theorem Yw_mulVec {Y : M k} {a : I → H} (h : Y ∈ tang k (A k a)) :
    Y.mulVec (w k a) = 0 := by
  funext i
  have hd := D_mem h (mem_A_w k a i)
  rw [D_sub, D_C, sub_zero, D_u] at hd
  exact hd

theorem Yw_formula (Y : M k) (i : I) :
    Y.mulVec (w k canonical) i = Y i 0 + Y i 55 := by
  change (∑ j, Y i j * w k canonical j) = _
  have he : ∀ j : I, w k canonical j = (if j = 0 then 1 else 0) + (if j = 55 then 1 else 0) := by
    intro j
    rw [w_val]
    by_cases h : j = 0
    · subst j
      norm_num
    · simp [h]
  simp [he, mul_add, Finset.sum_add_distrib]

theorem Yw_of_mem_tang {Y : M k} (h : Y ∈ tang k (A k canonical)) :
    ∀ i, Y i 0 + Y i 55 = 0 := by
  intro i
  rw [← Yw_formula, Yw_mulVec h]
  rfl

end CPMS
end
end
