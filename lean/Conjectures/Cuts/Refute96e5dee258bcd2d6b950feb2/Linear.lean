import Mathlib
import Conjectures.Cuts.Refute96e5dee258bcd2d6b950feb2.Fault
import Conjectures.Cuts.Refute96e5dee258bcd2d6b950feb2.Geometry
import Conjectures.Cuts.Refute96e5dee258bcd2d6b950feb2.Relation
import Conjectures.Cuts.Refute96e5dee258bcd2d6b950feb2.Space
import Conjectures.Cuts.Refute96e5dee258bcd2d6b950feb2.Third

/- AlgebraD -/

namespace Reed
open Finset
def orthD (b : ℕ) := ∀ j : ℕ, j < 3 → ∀ d : ℕ → ℝ,
  ∑ i ∈ I, (coefD b j i : ℝ) * lin (row b i) d = 0

theorem restrictD {b : ℕ} (o : orthD b) {S : Finset ℕ} (sub : S ⊆ I)
    {d : ℕ → ℝ} (h : homogeneous (row b) S d) (j : ℕ) (hj : j < 3) :
    ∑ i ∈ S, (coefD b j i : ℝ) * lin (row b i) d = 0 := by
  rw [← o j hj d]
  exact sum_subset sub fun i hi ni => by rw [h i (mem_sdiff.mpr ⟨hi, ni⟩), mul_zero]

private theorem twoAux {a b c d x y : ℝ}
    (h : a*x + b*y = 0) (g : c*x + d*y = 0) (r : a*d - b*c ≠ 0) :
    x = 0 ∧ y = 0 := by
  constructor
  · apply (mul_eq_zero.mp (show (a*d - b*c)*x = 0 by linear_combination d*h - b*g)).resolve_left r
  · apply (mul_eq_zero.mp (show (a*d - b*c)*y = 0 by linear_combination a*g - c*h)).resolve_left r

theorem smallZero {b : ℕ} (hb : b < 3) (o : orthD b) (pf : firstTest b = true)
    {S : Finset ℕ} (sub : S ⊆ I) (ok : crossing (row b) S)
    {d : ℕ → ℝ} (h : homogeneous (row b) S d) (n : S.card ≤ 2) :
    eqD d 0 := by
  have test := fun (i : ℕ) (hi : i ∈ I) =>
    (Bool.and_eq_true _ _).mp (List.all_eq_true.mp pf i (List.mem_range.mpr (mem_range.mp hi)))
  have l := restrictD o sub h 0 (by decide)
  have r := restrictD o sub h 1 (by decide)
  apply full_rank b hb
  intro i hi
  by_cases m : i ∈ S
  · by_cases two : S.card = 2
    · obtain ⟨j,k,ne,eq⟩ := card_eq_two.mp two
      have hj : j ∈ S := eq ▸ by simp
      have hk : k ∈ S := eq ▸ by simp
      have p := ClusterD.pair hb sub ok hj hk ne
      have s := List.all_eq_true.mp (test j (sub hj)).2 k
        (List.mem_range.mpr (mem_range.mp (sub hk)))
      have dn : dyad b j k ≠ 0 := by simpa [p] using s
      simp only [eq, sum_pair ne] at l r
      have zz := twoAux l r (by unfold dyad at dn; exact_mod_cast dn)
      rw [eq, mem_insert, mem_singleton] at m
      rcases m with rfl | rfl
      · exact zz.1
      · exact zz.2
    · have e : S = {i} := eq_singleton_iff_unique_mem.mpr
        ⟨m, fun j hj => card_le_one.mp (show S.card ≤ 1 by omega) j hj i m⟩
      rw [e,sum_singleton] at l
      have h0 : coefD b 0 i ≠ 0 := bne_iff_ne.mp (test i hi).1
      exact (mul_eq_zero.mp l).resolve_left (by exact_mod_cast h0)
  · exact h i (mem_sdiff.mpr ⟨hi, m⟩)

private theorem depAux {a b c d e f g h i x y z : ℝ}
    (l : a*x + (b*y + c*z) = 0)
    (m : d*x + (e*y + f*z) = 0)
    (n : g*x + (h*y + i*z) = 0) (nz : x ≠ 0) :
    (a*e-b*d)*i + (c*d-a*f)*h + (b*f-c*e)*g = 0 := by
  apply (mul_eq_zero.mp (show ((a*e-b*d)*i + (c*d-a*f)*h + (b*f-c*e)*g)*x = 0 by
    linear_combination (e*i-f*h)*l + (c*h-b*i)*m + (b*f-c*e)*n)).resolve_right nz

theorem keyFrame {b : ℕ} (hb : b < 3) (o : orthD b)
    (pf : firstTest b = true) (pl : lastTest b = true)
    {S : Finset ℕ} (sub : S ⊆ I) (ok : crossing (row b) S)
    {d : ℕ → ℝ} (h : homogeneous (row b) S d)
    (nz : ∀ i ∈ S, lin (row b i) d ≠ 0) (ne : ¬ eqD d 0) :
    ∃ f ∈ frames b, S = {f.i,f.j,f.k} := by
  have sz := narrow hb sub ok
  have three : S.card = 3 := by
    have : ¬ S.card ≤ 2 := fun e => ne (smallZero hb o pf sub ok h e)
    omega
  obtain ⟨i,j,k,hit,eq⟩ := all_three hb sub ok three
  have n := nz i (by rw [eq]; simp)
  have a := restrictD o sub h 0 (by decide)
  have c := restrictD o sub h 1 (by decide)
  have r := restrictD o sub h 2 (by decide)
  rw [eq] at three
  have jk : j ≠ k := by
    intro hkj
    rw [← hkj,insert_eq_of_mem (mem_singleton_self j)] at three
    exact (show ({i,j} : Finset ℕ).card ≤ 2 by
      simpa using card_insert_le i ({j} : Finset ℕ)) |>.not_gt (by omega)
  have ni : i ∉ ({j,k} : Finset ℕ) := by
    intro k1
    rw [insert_eq_of_mem k1, card_pair jk] at three
    omega
  simp only [eq, sum_insert ni, sum_pair jk] at a c r
  have det0 : triad b i j k = 0 := by
    unfold triad dyad
    exact_mod_cast depAux a c r n
  have ch := List.all_eq_true.mp pl (i,j,k) hit
  simp only [det0, bne_self_eq_false, Bool.false_or, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq] at ch
  obtain ⟨f,hf,⟨u,v⟩,w⟩ := ch
  exact ⟨f,hf,by rw [eq,u,v,w]⟩
end Reed

/- UniqueD -/

namespace Reed
theorem bothD (_ : 2 < 3) : orthD 2 ∧ firstTest 2 = true ∧ lastTest 2 = true :=
  ⟨relationD 2 (by decide),firstPass2,lastPass2⟩
end Reed

/- DyadM -/

namespace Reed
open Finset

set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem pairCheckM : (List.range 175).all (fun j => (List.range j).all
    (fun i => dyad 2 i j != 0)) = true := by decide +kernel

theorem pairsM {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I) (ne : i ≠ j) : dyad 2 i j ≠ 0 := by
  have step {a b : ℕ} (h : b ∈ I) (d : a < b) : dyad 2 a b ≠ 0 :=
    bne_iff_ne.mp (List.all_eq_true.mp (List.all_eq_true.mp pairCheckM b
      (List.mem_range.mpr (mem_range.mp h))) a (List.mem_range.mpr d))
  rcases lt_or_gt_of_ne ne with h|h
  · exact step hj h
  · exact sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp (step hi h)))

theorem pairElimM {a b c d x y : ℝ}
    (h : a*x + b*y = 0) (g : c*x + d*y = 0) (r : a*d - b*c ≠ 0) :
    x = 0 ∧ y = 0 := by
  constructor
  · apply (mul_eq_zero.mp (show (a*d - b*c)*x = 0 by linear_combination d*h - b*g)).resolve_left r
  · apply (mul_eq_zero.mp (show (a*d - b*c)*y = 0 by linear_combination a*g - c*h)).resolve_left r

theorem twoDeleteM (S : Finset ℕ) (hs : S ∈ I.powersetCard 2) (d : ℕ → ℝ)
    (h : homogeneous (row 2) S d) : eqD d 0 := by
  obtain ⟨sub,card⟩ := mem_powersetCard.mp hs
  obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp card
  have o := (bothD (by decide)).1
  have l := restrictD o sub h 0 (by decide)
  have r := restrictD o sub h 1 (by decide)
  rw [sum_pair ne] at l r
  have det := pairsM (i := i) (j := j) (sub (by simp)) (sub (by simp)) ne
  have v := pairElimM l r (by unfold dyad at det; exact_mod_cast det)
  apply full_rank 2 (by decide)
  intro k hk
  by_cases e : k ∈ ({i,j} : Finset ℕ)
  · rw [mem_insert,mem_singleton] at e
    rcases e with rfl|rfl
    · exact v.1
    · exact v.2
  · exact h k (mem_sdiff.mpr ⟨hk,e⟩)

theorem oneDeleteM (E : Finset ℕ) (he : E ∈ I.image (row 2)) (d : ℕ → ℝ)
    (h : ∀ U ∈ (I.image (row 2)).erase E, lin U d = 0) : eqD d 0 := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp he
  have sub : ({i} : Finset ℕ) ⊆ I := singleton_subset_iff.mpr hi
  have ok : crossing (row 2) {i} := by simp [crossing]
  have aux := bothD (by decide)
  apply smallZero (by decide : 2 < 3) aux.1 aux.2.1 sub ok _ (by simp)
  intro j hj
  obtain ⟨jj,ne⟩ := mem_sdiff.mp hj
  exact h _ (mem_erase.mpr ⟨data_diff 2 (by decide) j jj i hi
    (fun e => ne (mem_singleton.mpr e)),mem_image_of_mem _ jj⟩)

end Reed

/- MonoStars -/

namespace Reed
open Finset
namespace MonoStar

def triple (f : Frame) : Finset ℕ := {f.i,f.j,f.k}
def family : Finset (Finset ℕ) := ((frames 2).map triple).toFinset

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem checked : (frames 2).all (fun f => decide (f.x < 171 ∧ f.i < f.j ∧ f.j < f.k)) = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem count : family.card = 74 := by
  decide +kernel

theorem spec {f : Frame} (hf : f ∈ frames 2) : f.x ∈ D ∧ (triple f).card = 3 := by
  have h : f.x < 171 ∧ f.i < f.j ∧ f.j < f.k :=
    of_decide_eq_true (List.all_eq_true.mp checked f hf)
  exact ⟨mem_range.mpr h.1, by simp [triple,h.2.1.ne,h.2.2.ne,(h.2.1.trans h.2.2).ne]⟩

theorem common {f : Frame} (hf : f ∈ frames 2) :
    ∀ i ∈ triple f, f.x ∈ row 2 i := by
  obtain ⟨a,b,_⟩ := (shapeD (by decide : 2 < 3) hf).2 (mem_range.mp (spec hf).1)
  have ij := mem_inter.mp (show f.x ∈ row 2 f.i ∩ row 2 f.j by rw [a]; simp)
  have ik := mem_inter.mp (show f.x ∈ row 2 f.i ∩ row 2 f.k by rw [b]; simp)
  intro i hi
  simp only [triple,mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl
  · exact ij.1
  · exact ij.2
  · exact ik.2

theorem forward {S : Finset ℕ} (hs : S ∈ flips (row 2)) :
    ∃ f ∈ frames 2, S = triple f := by
  classical
  rw [flips,mem_filter,mem_powerset] at hs
  obtain ⟨sub,w,v,pw,pv,ne,sq,eq⟩ := hs
  have hb : 2 < 3 := by decide
  let m := fun i => w i + v i
  let d := fun i => w i - v i
  have pm : pos m := fun i hi => add_pos (pw i hi) (pv i hi)
  have both (V : Finset ℕ) : lin V m = lin V w + lin V v ∧ lin V d = lin V w - lin V v := by
    simpa only [one_mul,m,d] using lin_pm V 1 w v
  have dn (i : ℕ) (hi : i ∈ S) : lin (row 2 i) d ≠ 0 := by
    rw [← eq,mem_filter] at hi
    rw [(both _).2]
    exact sub_ne_zero.mpr hi.2
  have bm (i : ℕ) (hi : i ∈ S) : lin (row 2 i) m = 0 := by
    have h : lin (row 2 i) m * lin (row 2 i) d = 0 := by
      rw [(both _).1,(both _).2]
      nlinarith only [sq i (sub hi)]
    exact (mul_eq_zero.mp h).resolve_right (dn i hi)
  have ok : crossing (row 2) S := by
    intro i hi j hj ij
    exact balanced_cross pm (size_ok 2 hb i (sub hi)).2 (size_ok 2 hb j (sub hj)).2
      (size_ok 2 hb j (sub hj)).1 (data_diff 2 hb i (sub hi) j (sub hj) ij) (bm i hi) (bm j hj)
  have hd : homogeneous (row 2) S d := by
    intro i hi
    obtain ⟨ii,out⟩ := mem_sdiff.mp hi
    rw [(both _).2,sub_eq_zero]
    by_contra diff
    exact out (eq ▸ (mem_filter.mpr ⟨ii,diff⟩ :
      i ∈ I.filter fun j => lin (row 2 j) w ≠ lin (row 2 j) v))
  have nz : ¬ eqD d 0 := fun z => ne fun i hi => sub_eq_zero.mp (z i hi)
  exact keyFrame hb (bothD hb).1 (bothD hb).2.1 (bothD hb).2.2 sub ok hd dn nz

theorem flat_at {f : Frame} (hf : f ∈ frames 2) : flat (row 2) (triple f) := by
  have hb : 2 < 3 := by decide
  obtain ⟨⟨hi,hj,hk⟩,core⟩ := shapeD hb hf
  obtain ⟨a,b,c,u,v,w⟩ := core (mem_range.mp (spec hf).1)
  have room : 2 ≤ (D.erase f.x).card := by
    rw [card_erase_of_mem (spec hf).1,show D.card = 171 from card_range _]
    decide
  obtain ⟨C,sub,n⟩ := exists_subset_card_eq room
  obtain ⟨m,pm,mi,mj,mk,_⟩ := star_flat (size_ok 2 hb _ hi).1 (size_ok 2 hb _ hj).1
    (size_ok 2 hb _ hk).1 a b c u v w C (sub.trans (erase_subset _ _)) n
    (fun h => ((mem_erase.mp (sub h)).1 rfl).elim)
  refine ⟨m,pm,?_⟩
  intro i h
  simp only [triple,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl
  · exact mi
  · exact mj
  · exact mk

set_option maxRecDepth 4096 in
theorem backward {f : Frame} (hf : f ∈ frames 2) : triple f ∈ flips (row 2) := by
  classical
  obtain ⟨m,pm,bm⟩ := flat_at hf
  obtain ⟨_,hd,nz⟩ := drift_ok (by decide : 2 < 3) hf
  let d := drift f
  let a := (∑ i ∈ D, |d i| / m i) + 1
  have bound (i : ℕ) (hi : i ∈ D) : -(a * m i) < d i ∧ d i < a * m i := by
    rw [← abs_lt,← div_lt_iff₀ (pm i hi)]
    have u : |d i| / m i ≤ ∑ j ∈ D, |d j| / m j :=
      single_le_sum (f := fun j => |d j| / m j)
        (fun j hj => div_nonneg (abs_nonneg _) (pm j hj).le) hi
    exact u.trans_lt (lt_add_of_pos_right _ zero_lt_one)
  let w := fun i => a * m i + d i
  let v := fun i => a * m i - d i
  have pw : pos w := by
    intro i hi
    change 0 < a * m i + d i
    linarith only [(bound i hi).1]
  have pv : pos v := fun i hi => sub_pos.mpr (bound i hi).2
  have ne : ¬ eqD w v := by
    intro eq
    have z : lin (row 2 f.i) w = lin (row 2 f.i) v := by
      exact sum_congr rfl fun i hi => by rw [eq i hi]
    unfold w v at z
    rw [(lin_pm _ a m d).1,(lin_pm _ a m d).2] at z
    apply nz
    change lin (row 2 f.i) d = 0
    linarith only [z]
  have same (i : ℕ) (hi : i ∈ I) (out : i ∉ triple f) : lin (row 2 i) w = lin (row 2 i) v := by
    have zero : lin (row 2 i) d = 0 := hd i (mem_sdiff.mpr ⟨hi,out⟩)
    unfold w v
    rw [(lin_pm _ a m d).1,(lin_pm _ a m d).2,zero,add_zero,sub_zero]
  have sq (i : ℕ) (hi : i ∈ I) : (lin (row 2 i) w)^2 = (lin (row 2 i) v)^2 := by
    by_cases hit : i ∈ triple f
    · unfold w v
      rw [(lin_pm _ a m d).1,(lin_pm _ a m d).2,bm i hit]
      ring
    rw [same i hi hit]
  let S := I.filter fun i => lin (row 2 i) w ≠ lin (row 2 i) v
  have member : S ∈ flips (row 2) := by
    rw [flips,mem_filter,mem_powerset]
    exact ⟨filter_subset _ _,w,v,pw,pv,ne,sq,rfl⟩
  have sub : S ⊆ triple f := by
    intro i hi
    obtain ⟨ii,diff⟩ := mem_filter.mp hi
    by_contra out
    exact diff (same i ii out)
  obtain ⟨g,hg,eg⟩ := forward member
  have e : S = triple f := eq_of_subset_of_card_le sub (by rw [eg,(spec hf).2,(spec hg).2])
  exact e ▸ member

theorem precise : flips (row 2) = family := by
  ext S
  rw [family,List.mem_toFinset,List.mem_map]
  constructor
  · intro h
    obtain ⟨f,hf,e⟩ := forward h
    exact ⟨f,hf,e.symm⟩
  · rintro ⟨f,hf,rfl⟩
    exact backward hf

end MonoStar

theorem actual_flips : (flips (row 2)).card = 74 ∧
    ∀ G ∈ flips (row 2), G.card = 3 ∧ ∃ x ∈ D, ∀ i ∈ G, x ∈ row 2 i := by
  refine ⟨by rw [MonoStar.precise,MonoStar.count],?_⟩
  intro G h
  obtain ⟨f,hf,rfl⟩ := MonoStar.forward h
  exact ⟨(MonoStar.spec hf).2,f.x,(MonoStar.spec hf).1,MonoStar.common hf⟩

end Reed
