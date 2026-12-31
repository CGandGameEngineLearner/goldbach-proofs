import Conjectures.TriangleLogSaving.Eg05.LocalPlan
import Conjectures.TriangleLogSaving.Eg05.CutGrid

open Finset
open scoped Classical BigOperators
noncomputable section
namespace EG05.Local
open Uniform

variable {q : ℕ} [Fact q.Prime]

abbrev Five (q : ℕ) := ZMod q × ZMod q × ZMod q × ZMod q × ZMod q
abbrev Six (q : ℕ) := Five q × ZMod q

def atoms (q : ℕ) [Fact q.Prime] : Finset (ZMod q) := univ.erase 0
def pool (q : ℕ) [Fact q.Prime] : Finset (Five q) :=
  atoms q ×ˢ atoms q ×ˢ atoms q ×ˢ atoms q ×ˢ atoms q

def jig (x : Five q) (g : ZMod q) :=
  x.2.2.1*g+x.2.2.2.1*x.2.2.2.2-x.2.2.2.1*x.2.2.1

def teams (q : ℕ) [Fact q.Prime] :=
  (pool q ×ˢ atoms q).filter (fun p => jig p.1 p.2 ≠ 0)

lemma atom_mem {i : ZMod q} : i ∈ atoms q ↔ i ≠ 0 := by simp [atoms]

lemma atom_count (hq : 5 ≤ q) : (q:ℝ)/2 ≤ ↑(atoms q).card := by
  rw [atoms,card_erase_of_mem (mem_univ _),card_univ,ZMod.card,Nat.cast_sub (by omega)]
  have hh : 5 ≤ (q:ℝ) := by exact_mod_cast hq
  norm_num; linarith

lemma pool_count (hq : 5 ≤ q) : ((q:ℝ)/2)^5 ≤ ↑(pool q).card := by
  simp only [pool,card_product,Nat.cast_mul]
  apply (pow_le_pow_left₀ (by positivity) (atom_count hq) 5).trans_eq
  ring

lemma jig_count (hq : 5 ≤ q) {x : Five q} (hx : x ∈ pool q) :
    (q:ℝ)/2 ≤ ↑((atoms q).filter fun g => jig x g ≠ 0).card := by
  simp only [pool,mem_product,atom_mem] at hx
  have hc : ((atoms q).filter (fun g => ¬jig x g ≠ 0)).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    have h₁ := not_not.mp (mem_filter.mp ha).2
    have h₂ := not_not.mp (mem_filter.mp hb).2
    apply mul_left_cancel₀ hx.2.2.1
    unfold jig at h₁ h₂
    exact add_right_cancel (sub_left_inj.mp (h₁.trans h₂.symm))
  have he := card_filter_add_card_filter_not (s:=atoms q) (fun g => jig x g ≠ 0)
  have he' : (atoms q).card = q-1 := by
    rw [atoms,card_erase_of_mem (mem_univ _),card_univ,ZMod.card]
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<2)]
  exact_mod_cast (show q ≤ ((atoms q).filter fun g => jig x g ≠ 0).card * 2 by omega)

lemma team_count (hq : 5 ≤ q) : ((q:ℝ)/2)^6 ≤ ↑(teams q).card := by
  have he : ((teams q).card:ℝ) =
      ∑ x ∈ pool q, (↑((atoms q).filter fun g => jig x g ≠ 0).card:ℝ) := by
    simp only [teams,←sum_boole, sum_product]
  rw [he,pow_succ]
  refine (mul_le_mul_of_nonneg_right (pool_count hq) (by positivity)).trans ?_
  rw [←nsmul_eq_mul,←sum_const]
  exact sum_le_sum fun _ h => jig_count hq h

def form (x : Six q) (c : ZMod q) : Oct (ZMod q) :=
  ⟨x.1.1,x.1.2.1,c,x.1.2.2.1,x.1.2.2.2.1,
    x.1.2.1*jig x.1 x.2/(x.1.2.2.1*x.2),x.2,x.1.2.2.2.2⟩
def link (x : Six q) := x.1.1*jig x.1 x.2/(x.1.2.2.2.1*x.1.2.2.2.2)
def back (x : Oct (ZMod q)) : Six q := ((x.a,x.b,x.d,x.e,x.h),x.g)

lemma form_ok {x : Six q} (hx : x ∈ teams q) {c : ZMod q} (hc : c ≠ 0) :
    all8 IsUnit (form x c) ∧ (form x c).P = 0 := by
  simp only [teams,mem_filter,mem_product,pool,atom_mem] at hx
  obtain ⟨⟨⟨ha,hb,hd,he,hh⟩,hg⟩,hj⟩ := hx
  constructor
  · simp only [all8,form,isUnit_iff_ne_zero]
    exact ⟨ha,hb,hc,hd,he,div_ne_zero (mul_ne_zero hb hj) (mul_ne_zero hd hg),hg,hh⟩
  · change _ / (x.1.2.2.1*x.2) * (x.1.2.2.1*x.2) - x.1.2.1*jig x.1 x.2 = 0
    rw [div_mul_cancel₀ _ (mul_ne_zero hd hg),sub_self]

lemma link_ok {x : Six q} (hx : x ∈ teams q) :
    all8 IsUnit (form x (link x)) ∧
    (form x (link x)).P = 0 ∧ (form x (link x)).Q = 0 ∧
    (form x (link x)).Rr = 0 ∧ (form x (link x)).Sg = 0 := by
  have hu := hx
  simp only [teams,mem_filter,mem_product,pool,atom_mem] at hx
  obtain ⟨⟨⟨ha,hb,hd,he,hh⟩,hg⟩,hj⟩ := hx
  have hl : link x ≠ 0 := div_ne_zero (mul_ne_zero ha hj) (mul_ne_zero he hh)
  obtain ⟨hi,hp⟩ := form_ok hu hl
  have hq : (form x (link x)).Q = 0 := by
    change x.1.1*jig x.1 x.2 - link x*(x.1.2.2.2.1*x.1.2.2.2.2) = 0
    rw [link,div_mul_cancel₀ _ (mul_ne_zero he hh),sub_self]
  exact ⟨hi,hp,hq,(form x (link x)).other_zero hd he hp hq⟩

end EG05.Local
end
