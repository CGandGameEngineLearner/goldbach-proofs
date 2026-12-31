import Conjectures.TriangleLogSaving.Eg05.Slices

open Finset
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace EG05

variable {M W k j : ℕ} {U : Box} {x y : Seed}

structure Layer (x : Seed) (M W : ℕ) : Prop where
  a : Sized M W x.a
  b : Sized M W x.b
  c : Sized M W x.c
  d : Sized M W x.d
  e : Sized M W x.e
  f : Sized M W x.f
  g : Sized M W x.g
  h : Sized M W x.h

lemma Ready.layer (h : Ready U M W) (hx : x ∈ U.points) : Layer x M W := by
  obtain ⟨a,b,c,d,e,f,g,hx'⟩ := Oct.mem_points.mp hx
  exact ⟨h.rhs.anchor _ (mem_inter.mpr ⟨a,a⟩),h.lhs.anchor _ (mem_inter.mpr ⟨b,b⟩),
    h.rhs.left.f _ c,h.lhs.left.d _ d,h.rhs.left.d _ e,h.lhs.left.f _ f,
    h.lhs.left.g _ g,h.rhs.left.g _ hx'⟩

lemma Ready.points_le (h : Ready U M W) : U.points.card ≤ M^8 := by
  rw [U.points_card,Oct.nodes,Oct.pieces,card_product,card_product]
  have ha : U.a.card ≤ M := Sized.card fun _ hp => h.rhs.anchor _ (mem_inter.mpr ⟨hp,hp⟩)
  have hb : U.b.card ≤ M := Sized.card fun _ hp => h.lhs.anchor _ (mem_inter.mpr ⟨hp,hp⟩)
  exact (Nat.mul_le_mul (Nat.mul_le_mul ha hb)
    (Nat.mul_le_mul h.lhs.left.termCard h.rhs.left.termCard)).trans_eq (by ring)

lemma Sized.nonzero {n : ℕ} (h : Sized M W n)
    (s : Span M W) (hk : k.Prime) (hw : k ≤ W) : (n:ZMod k) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro hd
  have h1 : k ∣ 1 := by
    rw [← (h.coprime s hk.pos hw).gcd_eq_one]
    exact Nat.dvd_gcd hd (dvd_refl _)
  exact hk.ne_one (Nat.eq_one_of_dvd_one h1)

def track (k : ℕ) (x : Seed) := ((stem x,(x.d,x.g),x.e,x.h),x.c/k,x.f/k)

lemma cancel_res {a b : ℕ} (_hk : 0 < k) (e : (a:ZMod k) = b) (h : a/k = b/k) : a = b := by
  have he := (ZMod.natCast_eq_natCast_iff a b k).mp e
  calc
    _ = a % k + k*(a/k) := (Nat.mod_add_div _ _).symm
    _ = b % k + k*(b/k) := by rw [h,show a % k = b % k from he]
    _ = _ := Nat.mod_add_div _ _

lemma track_inj (s : Span M W) (hk : k.Prime) (hw : k ≤ W)
    (h : Layer x M W) (hx : Divides k x) (hy : Divides k y)
    (he : track k x = track k y) : x = y := by
  let _ : Fact k.Prime := ⟨hk⟩
  simp only [track,stem,Prod.mk.injEq] at he
  obtain ⟨⟨⟨ha,hb⟩,⟨hd,hg⟩,he,hh⟩,hc,hf⟩ := he
  obtain ⟨hpx,hqx⟩ := (divides_iff _ _).mp hx
  obtain ⟨hpy,hqy⟩ := (divides_iff _ _).mp hy
  simp only [Oct.P,Oct.Q,Oct.J,Oct.X,Oct.Y,residue,Oct.map,sub_eq_zero,
    ← ha,← hb,← hd,← hg,← he,← hh] at hpx hqx hpy hqy
  have ec : (x.c:ZMod k) = y.c := mul_right_cancel₀
    (mul_ne_zero (h.e.nonzero s hk hw) (h.h.nonzero s hk hw)) (hqx.symm.trans hqy)
  have ef : (x.f:ZMod k) = y.f := mul_right_cancel₀
    (mul_ne_zero (h.d.nonzero s hk hw) (h.g.nonzero s hk hw)) (hpx.trans hpy.symm)
  exact Oct.ext_eq.mpr ⟨ha,hb,cancel_res hk.pos ec hc,hd,he,cancel_res hk.pos ef hf,hg,hh⟩

lemma Ready.eligible_card (h : Ready U M W) (s : Span M W) (hk : k.Prime) (hw : k ≤ W) :
    (U.eligible k).card * k^2 ≤ 4*M^8 := by
  let B := range M ×ˢ range M
  let D := range (M/k+1)
  let T := (B ×ˢ B ×ˢ B) ×ˢ D ×ˢ D
  have ht (x) (hx : x ∈ U.eligible k) : track k x ∈ T := by
    have a := h.layer (mem_eligible.mp hx).1
    simp only [track,stem,T,B,D,mem_product,mem_range,Nat.lt_succ_iff]
    exact ⟨⟨⟨a.a.hi,a.b.hi⟩,⟨a.d.hi,a.g.hi⟩,a.e.hi,a.h.hi⟩,
      Nat.div_le_div_right a.c.hi.le,Nat.div_le_div_right a.f.hi.le⟩
  have hu : (U.eligible k).card ≤ T.card := by
    apply card_le_card_of_injOn (track k) ht
    intro x hx y hy e
    exact track_inj s hk hw (h.layer (mem_eligible.mp hx).1)
      (mem_eligible.mp hx).2 (mem_eligible.mp hy).2 e
  have hm : (M/k+1)*k ≤ 2*M := by
    rw [add_mul,one_mul,two_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) (hw.trans s.wm)
  apply le_trans (Nat.mul_le_mul_right _ hu)
  simp only [T,B,D,card_product,card_range]
  convert Nat.mul_le_mul_left (M^6) (Nat.pow_le_pow_left hm 2) using 1 <;> ring

def height (M : ℕ) := 1 + Real.log M

lemma one_height (M : ℕ) : 1 ≤ height M := le_add_of_nonneg_right (mass_nonneg M)
lemma pos_height (M : ℕ) : 0 < height M := zero_lt_one.trans_le (one_height M)

lemma Sized.log_le {n : ℕ} (h : Sized M W n) : EG05.mass n ≤ height M :=
  (Real.log_le_log (by exact_mod_cast h.prime.pos : (0:ℝ) < n)
    (by exact_mod_cast h.hi.le : (n:ℝ) ≤ M)).trans (le_add_of_nonneg_left zero_le_one)

lemma Layer.load_le (h : Layer x M W) : load (twig x) ≤ height M^6 := by
  have hu {p : Core} {z : ℕ} (a : Sized M W p.1) (b : Sized M W p.2) (c : Sized M W z) :
      mass3 (p,z) ≤ height M^3 := by
    rw [mass3,mass2,pow_succ,sq]
    exact mul_le_mul (mul_le_mul a.log_le b.log_le (mass_nonneg _) (pos_height _).le)
      c.log_le (mass_nonneg _) (by have := pos_height M; positivity)
  rw [load,show height M^6 = height M^3 * height M^3 by ring]
  exact mul_le_mul (hu (p:=(x.d,x.g)) h.d h.g h.f) (hu (p:=(x.e,x.h)) h.e h.h h.c)
    (mass3_nonneg _) (by have := pos_height M; positivity)

lemma Layer.anchor_le (h : Layer x M W) : mass2 (stem x) ≤ height M^2 := by
  rw [sq]
  exact mul_le_mul h.a.log_le h.b.log_le (mass_nonneg _) (pos_height _).le

lemma Layer.weight_le (h : Layer x M W) : weight x ≤ height M^8 :=
  (mul_le_mul h.anchor_le h.load_le (load_nonneg _) (by positivity)).trans_eq (by ring)

lemma Layer.shared_le (h : Layer x M W) : shared (x,x) ≤ height M^14 :=
  (mul_le_mul h.weight_le h.load_le (load_nonneg _) (by positivity)).trans_eq (by ring)

lemma Ready.equal_sum (h : Ready U M W) (s : Span M W) (hk : k.Prime) (hw : k ≤ W) (j : ℕ) :
    ∑ x ∈ clash (U.eligible k) (U.eligible j), 4*equalMass k j x ≤
      if k = j then 16*(M:ℝ)^8*height M^14/k^2 else 0 := by
  by_cases he : k = j
  · subst j
    let B := U.eligible k
    have hh : (∑ p ∈ clash B B, 4*equalMass k k p) = ∑ x ∈ B, 4*shared (x,x) := by
      rw [clash,sum_filter,sum_product]
      refine sum_congr rfl fun x hx => ?_
      rw [sum_eq_single_of_mem x hx]
      · simp [equalMass]
      · intro y _ hn
        simp [equalMass,Ne.symm hn]
    rw [hh,ite_eq_left rfl]
    apply le_trans (b:=∑ _x ∈ B, 4*height M^14)
    · exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
        (h.layer (mem_eligible.mp hx).1).shared_le (by norm_num)
    have hc : (B.card:ℝ)*k^2 ≤ 4*(M:ℝ)^8 := by exact_mod_cast h.eligible_card s hk hw
    have hp := hk.pos
    rw [sum_const,nsmul_eq_mul,le_div_iff₀ (by positivity)]
    convert mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 4*height M^14) using 1 <;> ring
  · simp [equalMass,he]

structure Moduli (J : Finset ℕ) (K W : ℕ) : Prop where
  positive : 0 < K
  small : K ≤ W
  count : J.card ≤ 2*K
  prime : ∀ k ∈ J, k.Prime
  lower : ∀ k ∈ J, K ≤ k
  upper : ∀ k ∈ J, k ≤ W

variable {L K : ℕ} [NeZero L] {J : Finset ℕ}

lemma Moduli.pairs (m : Moduli J K W) (hk : k ∈ J) (hj : j ∈ J) :
    PairSize W j k := ⟨(m.prime _ hj).pos,(m.prime _ hk).pos,m.upper _ hj,m.upper _ hk⟩

lemma Ready.fixed_defect (h : Ready U M W) (s : Scale M W) (r : Room M L)
    (m : Moduli J K W) (hk : k ∈ J) (hj : j ∈ J) :
    ‖defect U k j M W L‖ ≤
      (if j = k then 16*(M:ℝ)^8*height M^14/K^2 else 0) + (M:ℝ)^8/W^84 := by
  have h' := m.prime k hk
  refine (h.defect_le s r (m.pairs hk hj) h' (m.prime _ hj)).trans
    (add_le_add ((h.equal_sum s.toSpan h' (m.upper _ hk) j).trans ?_) le_rfl)
  simp only [eq_comm (a:=k) (b:=j)]
  split
  · have hp := m.positive
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by exact_mod_cast Nat.pow_le_pow_left (m.lower _ hk) 2)
  · exact le_rfl

theorem Ready.total_defect (h : Ready U M W) (s : Scale M W) (r : Room M L)
    (m : Moduli J K W) :
    ‖∑ k ∈ J, ∑ j ∈ J, defect U k j M W L‖ ≤ 36*(M:ℝ)^8*height M^14/K := by
  have hp := m.positive
  have hw := s.pos
  have hc : (J.card:ℝ) ≤ 2*K := by exact_mod_cast m.count
  let d := 16*(M:ℝ)^8*height M^14/K^2
  let e := (M:ℝ)^8/W^84
  have f (k) (hk : k ∈ J) : ‖∑ j ∈ J, defect U k j M W L‖ ≤ d + 2*K*e := by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun j hj =>
      h.fixed_defect s r m hk hj).trans ?_)
    rw [sum_add_distrib,sum_ite_eq' _ k,ite_eq_left hk,sum_const,nsmul_eq_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hc (by positivity))
  refine (norm_sum_le _ _).trans ((sum_le_sum f).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_right hc (by unfold d e; positivity))
  have hke : (2:ℝ)*K*e ≤ 2*(M:ℝ)^8*height M^14/K^2 := by
    have hkw : (K:ℝ)^3 ≤ (W:ℝ)^84 := by
      exact_mod_cast (Nat.pow_le_pow_left m.small 3).trans (Nat.pow_le_pow_right s.pos (by decide))
    have hl := hkw.trans (le_mul_of_one_le_left (by positivity : 0 ≤ (W:ℝ)^84)
      (one_le_pow₀ (one_height M) (n:=14)))
    rw [show e = _ from rfl,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    convert mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2*(M:ℝ)^8) using 1 <;> ring
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hke) (by positivity))
  unfold d
  apply le_of_eq
  field_simp
  ring

end EG05
end
