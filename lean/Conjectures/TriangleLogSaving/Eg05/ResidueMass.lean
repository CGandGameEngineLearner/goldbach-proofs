import Conjectures.TriangleLogSaving.Eg05.JoinPrimes
import Conjectures.TriangleLogSaving.Eg05.Projection

open Finset
open scoped Classical BigOperators
noncomputable section
namespace EG05.Local

variable {M P W A F D E k a b c d q : ℕ} {B : Oct Segment} {I : Segment} {x y : Seed}

def fibre (B : Oct Segment) (q : ℕ) (x : Seed) : Box :=
  ⟨B.a.classSet q x.a,B.b.classSet q x.b,B.c.classSet q x.c,B.d.classSet q x.d,
    B.e.classSet q x.e,B.f.classSet q x.f,B.g.classSet q x.g,B.h.classSet q x.h⟩

def color (B : Oct Segment) := fibre B 8 pattern

lemma fibre_mem : y ∈ (fibre B q x).points ↔ y ∈ B.box.points ∧ residue q y = residue q x := by
  simp only [fibre,Oct.mem_points,Oct.box,Oct.map,Segment.classSet,mem_filter,same_iff,Nat.ModEq]
  tauto

lemma color_mem : x ∈ (color B).points ↔ x ∈ B.box.points ∧ Pattern x := fibre_mem

def pick (I : Segment) (q a : ℕ) := ∑ n ∈ I.classSet q a, mass n
def part (A q : ℕ) := (A:ℝ)/(200000*q)

lemma part_pos (A q : ℕ) : 0 ≤ part A q := by unfold part; positivity
lemma pick_pos (I : Segment) (q a : ℕ) : 0 ≤ pick I q a :=
  sum_nonneg fun _ _ => mass_nonneg _

lemma pick_bound (h : Level M P W) (g : Lane I M W A)
    (hq : 0 < q) (hu : q ≤ P^10) (ha : a.Coprime q) :
    part A q ≤ pick I q a := by
  have hqM : q ≤ M := hu.trans ((Nat.pow_le_pow_right h.ppos
    (show 10 ≤ 100 by decide)).trans_eq h.sized.symm)
  have he := (abs_le.mp (h.progress I g.toProper q a hq hqM ha)).1
  have ht : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hh : (q.totient:ℝ) ≤ q := by exact_mod_cast Nat.totient_le _
  have h₁ : 2*part A q ≤ (I.base.card:ℝ)/q.totient := by
    apply le_trans _ (div_le_div_of_nonneg_left (Nat.cast_nonneg I.base.card) ht hh)
    have hs : (A:ℝ) ≤ 100000*I.base.card := by exact_mod_cast g.length
    rw [part]
    field_simp
    linarith
  have h₂ : (P:ℝ)^60 ≤ part A q := by
    rw [part,le_div_iff₀ (by positivity)]
    have hl : 200000 ≤ P^3 := (show 200000 ≤ 100^3 by decide).trans
      (Nat.pow_le_pow_left h.wideP 3)
    have hm := (Nat.mul_le_mul_left (P^60) (Nat.mul_le_mul hl hu)).trans
      ((show P^60*(P^3*P^10) = P^73 by ring).le.trans
        ((Nat.pow_le_pow_right h.ppos (show 73 ≤ 99 by decide)).trans (h.small g.low).le))
    exact_mod_cast hm
  unfold pick
  linarith only [h₁,h₂,he]

lemma fibre_sum (B : Oct Segment) (q : ℕ) (x : Seed) :
    (∑ y ∈ (fibre B q x).points, weight y) =
    (pick B.a q x.a*pick B.b q x.b) *
      ((pick B.d q x.d * pick B.g q x.g * pick B.f q x.f) *
        (pick B.e q x.e * pick B.h q x.h * pick B.c q x.c)) := by
  rw [Oct.sum_points]
  simp only [Oct.nodes,Oct.pieces,Oct.left,Oct.right,Band.terms,Band.base,sum_product,
    weight,mass2,mass3,stem,twig,plant,load,←sum_mul,←mul_sum,pick,fibre]

def unitPay (A F D E q : ℕ) := volume A F D E^2 / (200000*(q:ℝ))^8

lemma unitPay_pos (A F D E q : ℕ) : 0 ≤ unitPay A F D E q := by unfold unitPay; positivity

lemma fibre_mass (h : Level M P W) (s : Shape B M W A F D E)
    (hq : 0 < q) (hu : q ≤ P^10) (hx : reduced q x) :
    unitPay A F D E q ≤ ∑ y ∈ (fibre B q x).points, weight y := by
  obtain ⟨ha,hb,hc,hd,he,hf,hg,hh⟩ := hx
  have h₁ := mul_le_mul (pick_bound h s.a hq hu ha) (pick_bound h s.b hq hu hb) (part_pos ..) (pick_pos ..)
  have h₂ := mul_le_mul (pick_bound h s.d hq hu hd) (pick_bound h s.g hq hu hg) (part_pos ..) (pick_pos ..)
  have h₃ := mul_le_mul (pick_bound h s.e hq hu he) (pick_bound h s.h hq hu hh) (part_pos ..) (pick_pos ..)
  have h₄ := mul_le_mul h₂ (pick_bound h s.f hq hu hf) (part_pos _ _)
    (mul_nonneg (pick_pos ..) (pick_pos ..))
  have h₅ := mul_le_mul h₃ (pick_bound h s.c hq hu hc) (part_pos _ _)
    (mul_nonneg (pick_pos ..) (pick_pos ..))
  rw [fibre_sum]
  refine le_trans (le_of_eq ?_) (mul_le_mul h₁ (mul_le_mul h₄ h₅
    (mul_nonneg (mul_nonneg (part_pos ..) (part_pos ..)) (part_pos ..))
    (mul_nonneg (mul_nonneg (pick_pos ..) (pick_pos ..)) (pick_pos ..)))
    (by unfold part; positivity) (mul_nonneg (pick_pos ..) (pick_pos ..)))
  unfold unitPay volume part
  ring

lemma Plan.mass {G : Seed → Prop} {L : ℝ} (p : Plan q L G)
    (h : Level M P W) (s : Shape B M W A F D E)
    (hq : 0 < q) (hu : q ≤ P^10) :
    L * unitPay A F D E q ≤ ∑ y ∈ B.box.points.filter G, weight y := by
  obtain ⟨S,hs,hr,hi,hg⟩ := p
  let U := fun x => (fibre B q x).points
  have hd : (↑S : Set Seed).PairwiseDisjoint U := by
    intro i hi' j hj' hne
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    exact hne (hi hi' hj' ((fibre_mem.mp hz).2.symm.trans (fibre_mem.mp hz').2))
  have hi' : S.biUnion U ⊆ B.box.points.filter G := by
    intro z hz
    obtain ⟨i,hi',hz⟩ := mem_biUnion.mp hz
    obtain ⟨hm,he⟩ := fibre_mem.mp hz
    exact mem_filter.mpr ⟨hm,hg i hi' z he⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hi' (fun _ _ _ => weight_nonneg _))
  rw [sum_biUnion hd]
  apply (mul_le_mul_of_nonneg_right hs (unitPay_pos ..)).trans
  rw [←nsmul_eq_mul,←sum_const]
  exact sum_le_sum fun i hi => fibre_mass h s hq hu (hr i hi)

end EG05.Local
end
