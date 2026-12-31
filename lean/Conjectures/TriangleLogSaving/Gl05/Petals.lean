import Conjectures.TriangleLogSaving.Gl05.Plenty
import Conjectures.TriangleLogSaving.Gl05.Board

-- Adapted from our GQ03 with original credits.
namespace PeakGL
open Finset Filter Real
open scoped Classical
noncomputable section

def unit (h r : ℕ) : V := ![(h:ℤ)+1000*r,r]
def offs (i : Fin 9) : Finset ℤ :=
   ![{0},{0},{0},{0},{0},{0,2},{0,4},{0},{0}] i
def rowOK (M : ℕ) (v : V) (r : ℕ) (i : Fin 9) (x : ℕ) : Prop :=
  ∀ j ∈ offs i, center M v ((x:ℤ)+j*r) ∧
    ((x:ℤ)+j*r) % 5 = (if i=4 then 4 else 1)

private def seeds (i : Fin 9) := insert 0 (offs i)
private def spokes : Finset ℤ := {1,-1,100,-100,102,-102,104,-104,1000,-1000}
private def leftP (i : Fin 9) := (seeds i).biUnion fun j => spokes.image (fun b => 1000+j+b)
private def rightP (i : Fin 9) := (seeds i).image (fun j => -j)
private def avoidP (i : Fin 9) : Finset ℤ :=
  (seeds i).biUnion fun j => insert (2000-j)
    ((spokes.filter fun b => -104 ≤ b ∧ b ≤ 104).image fun b => 1000-j-b)

private lemma seedBounds (i : Fin 9) :
    seeds i ⊆ Icc (0:ℤ) 4 ∧ (seeds i).card ≤ if i.val < 4 then 1 else 3 := by
  fin_cases i <;> decide

private lemma avoidBounds (i : Fin 9) : avoidP i ⊆ Icc (700:ℤ) 2000 := by
  intro x hx
  obtain ⟨j,hj,h⟩ := mem_biUnion.mp hx
  obtain ⟨jl,ju⟩ := mem_Icc.mp ((seedBounds i).1 hj)
  rcases mem_insert.mp h with rfl | h
  · exact mem_Icc.mpr (by omega)
  obtain ⟨b,hb,rfl⟩ := mem_image.mp h
  have := (mem_filter.mp hb).2
  exact mem_Icc.mpr (by omega)

private lemma leftMem (i : Fin 9) {j b : ℤ} (hj : j ∈ seeds i) (hb : b ∈ spokes) :
    1000+j+b ∈ leftP i :=
  mem_biUnion.mpr ⟨j,hj,mem_image.mpr ⟨b,hb,rfl⟩⟩

private lemma config (i : Fin 9) :
    leftP i ⊆ window 3000 ∧ rightP i ⊆ window 3000 ∧ avoidP i ⊆ window 3000 ∧
    0 ∈ leftP i ∧ 0 ∈ rightP i ∧ Disjoint (avoidP i) (rightP i) ∧
    (leftP i).card + (rightP i).card ≤ if i.val < 4 then 11 else 33 := by
  have hs := (seedBounds i).1
  have hz : (0:ℤ) ∈ seeds i := mem_insert_self _ _
  have hb : ∀ b ∈ spokes, -1000 ≤ b ∧ b ≤ 1000 := by decide
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨j,hj,h⟩ := mem_biUnion.mp hx
    obtain ⟨b,hb',rfl⟩ := mem_image.mp h
    have := mem_Icc.mp (hs hj)
    have := hb b hb'
    apply mem_Icc.mpr
    omega
  · intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    have := mem_Icc.mp (hs hj)
    apply mem_Icc.mpr
    omega
  · intro x hx
    have := mem_Icc.mp (avoidBounds i hx)
    apply mem_Icc.mpr
    omega
  · simpa using leftMem i hz (show (-1000:ℤ) ∈ spokes by decide)
  · exact mem_image.mpr ⟨0,hz,neg_zero⟩
  · refine disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    have := mem_Icc.mp (hs hj)
    have := mem_Icc.mp (avoidBounds i hx)
    omega
  · have h : (leftP i).card ≤ (seeds i).card*10 := by
      refine card_biUnion_le.trans ?_
      calc
        _ ≤ ∑ _j ∈ seeds i, 10 := sum_le_sum fun _ _ =>
          card_image_le.trans (show spokes.card ≤ 10 by decide)
        _ = _ := by simp
    have h' : (rightP i).card ≤ (seeds i).card := card_image_le
    have hk := (seedBounds i).2
    split <;> split at hk <;> omega

private lemma armCode {h r : ℕ} {d : ℤ} (hd : d ∈ arms (unit h r)) :
    ∃ b ∈ spokes, -104 ≤ b ∧ b ≤ 104 ∧ d = b*r := by
  have pos (i : Fin 4) : ∃ b : ℤ, b ∈ spokes ∧ -b ∈ spokes ∧
      0 ≤ b ∧ b ≤ 104 ∧ D (unit h r) i = b*r := by
    fin_cases i
    · exact ⟨100,by decide,by decide,by decide,by decide,rfl⟩
    · exact ⟨102,by decide,by decide,by decide,by decide,rfl⟩
    · exact ⟨104,by decide,by decide,by decide,by decide,rfl⟩
    · exact ⟨1,by decide,by decide,by decide,by decide,by simp [D,R,unit]⟩
  rcases mem_union.mp hd with hd|hd
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hd
    obtain ⟨b,hb,_,hl,hu,he⟩ := pos i
    exact ⟨b,hb,by omega,hu,he⟩
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hd
    obtain ⟨b,_,hb,hl,hu,he⟩ := pos i
    exact ⟨-b,hb,by omega,by omega,by rw [he, neg_mul]⟩

private lemma convertRow {M h r x : ℕ} {i : Fin 9} (hc : chart 3000 M h r)
    (hx : viable 3000 M h r (decide (i = 4)) (leftP i) (rightP i) (avoidP i) x) :
    rowOK M (unit h r) r i (x+1000*r) := by
  obtain ⟨_,_,_,hr,_,hd⟩ := hc
  obtain ⟨hx,hu,he,hp,hq,hj⟩ := hx
  intro j hj'
  have hjs : j ∈ seeds i := mem_insert_of_mem hj'
  obtain ⟨jl,ju⟩ := mem_Icc.mp ((seedBounds i).1 hjs)
  have jp := mul_nonneg jl (Int.natCast_nonneg r)
  have jq := mul_le_mul_of_nonneg_right ju (Int.natCast_nonneg r)
  constructor
  · unfold center
    push_cast
    rw [show H (unit h r) = (h:ℤ)+1000*r from rfl, show S (unit h r) = 1000*(r:ℤ) from rfl]
    refine ⟨⟨by omega, by omega⟩,?_,?_,?_,?_,?_,?_⟩
    · have ht := hj (2000-j) (mem_biUnion.mpr ⟨j,hjs,mem_insert_self _ _⟩)
      convert ht using 4
      ring
    · intro d hd'
      obtain ⟨b,hb,bl,bu,rfl⟩ := armCode hd'
      have ht := hj (1000-j-b) (mem_biUnion.mpr ⟨j,hjs,mem_insert_of_mem
        (mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,bl,bu⟩,rfl⟩)⟩)
      convert ht using 4
      ring
    · have ht := hq (-j) (mem_image.mpr ⟨j,hjs,rfl⟩)
      convert ht using 3
      ring
    · convert hp _ (leftMem i hjs (show 1000 ∈ spokes by decide)) using 2
      ring
    · convert hp _ (leftMem i hjs (show -1000 ∈ spokes by decide)) using 2
      ring
    · intro d hd'
      obtain ⟨b,hb,_,_,rfl⟩ := armCode hd'
      convert hp _ (leftMem i hjs hb) using 2
      ring
  · have h5 : (5:ℤ) ∣ (r:ℤ) := by exact_mod_cast dvd_trans (by decide : 5 ∣ 10) hd
    push_cast
    rw [Int.add_emod, Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_right h5 j),
        Int.add_emod (x:ℤ), Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_right h5 1000)]
    simpa using he

theorem petals :
   ∃ c : ℝ, 0 < c ∧ ∀ M₀ : ℕ, ∃ M h r : ℕ, M₀ ≤ M ∧ chart 3000 M h r ∧
     ∀ i : Fin 9, ∃ T : Finset ℕ,
       (∀ x ∈ T, rowOK M (unit h r) r i x) ∧
       c*M ≤ T.card * (log M)^(if i.val < 4 then (11:ℕ) else 33) := by
  obtain ⟨c,hc,hp⟩ := plenty 3000 (by decide)
  refine ⟨c,hc,?_⟩
  intro M₀
  obtain ⟨M,h,r,hM,ha,hp⟩ := hp (max 2000 M₀)
  refine ⟨M,h,r,(le_max_right _ _).trans hM,ha,?_⟩
  intro i
  obtain ⟨hl,hr,hj,h0,h1,hdis,hsize⟩ := config i
  obtain ⟨T,ht,hc'⟩ := hp (decide (i=4)) _ _ _ hl hr hj h0 h1 hdis
  refine ⟨T.image (· + 1000*r),?_,hc'.trans ?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact convertRow ha (ht x hx)
  rw [card_image_of_injective _ (fun _ _ e => Nat.add_right_cancel e)]
  have hlog : 1 ≤ log M := by
    rw [← Real.exp_le_exp, Real.exp_log (by exact_mod_cast (by omega : 0 < M))]
    exact Real.exp_one_lt_d9.le.trans (by
      have hM' : (2000:ℝ) ≤ M := by exact_mod_cast (by omega : 2000 ≤ M)
      linarith)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlog hsize) (by positivity)

end
end PeakGL
