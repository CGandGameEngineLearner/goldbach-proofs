import Erdos963AdjacentClasses

/-! The eight normalized successor shapes in the seven-before-six argument.
The seven two-plus-four rows each give a dissociated tuple. In the remaining
shape at least one of the last two three-plus-three rows gives such a tuple. -/

namespace Erdos963AdjacentHexagon.Reverse

private def netOne (a b c : ℤ) : Finset ℤ :=
  {a, b, c, a+b-c, a+c-b, b+c-a}

private def neighbors (s : Finset ℤ) (g : ℤ) : Finset ℤ :=
  s.image (· + g) ∪ s.image (· - g)

/-- Odd differences one, three and five restrict each point of the other triple. -/
theorem possible_odd_positions :
    let s := netOne 0 2 6
    neighbors s 1 ∩ neighbors s 3 ∩ neighbors s 5 = {-3, -1, 1, 3, 5, 7, 9} := by
  decide

def positions : Fin 9 → Fin 6 → ℤ :=
  ![![0, 5, -3, -1, 0, 6], ![0, 3, -1, 0, 1, 6],
    ![0, 3, 0, 1, 2, 7], ![0, 5, 0, 2, 3, 9],
    ![0, 5, -1, 0, 3, 6], ![0, 3, 0, 1, 2, 7],
    ![0, 5, 0, 2, 3, 9], ![0, 1, 2, -3, 0, 3], ![3, 4, 6, -3, 2, 6]]

private def shape : Fin 9 → Finset ℤ :=
  ![{-3,-1,0,2,3,6}, {-1,0,1,2,5,6}, {0,1,2,3,6,7},
    {0,2,3,5,6,9}, {-1,0,2,3,5,6}, {0,1,2,5,6,7},
    {0,2,3,6,7,9}, {-3,0,1,2,3,6}, {-3,0,1,2,3,6}]

/-- Every named index belongs to its indicated arithmetic progression or six-point shape. -/
theorem positions_mem : ∀ (o : Fin 9) (i : Fin 6),
    if i.val < (if o.val < 7 then 2 else 3) then
      0 ≤ positions o i ∧ positions o i ≤ 6
    else positions o i ∈ shape o := by decide +kernel

private def firstTotal (o : Fin 9) (i j k : ℤ) : ℤ :=
  i+j+(if o.val < 7 then 0 else k)

private def secondTotal (o : Fin 9) (k l m n : ℤ) : ℤ :=
  (if o.val < 7 then k else 0)+l+m+n

private def offsets (o : Fin 9) (i j k l m n : ℤ) : ℤ :=
  i*positions o 0+j*positions o 1+k*positions o 2+
    l*positions o 3+m*positions o 4+n*positions o 5

private def options (o : Fin 9) : Finset ℤ :=
  if o.val < 7 then ∅ else
    if o.val = 7 then {-3,0,3,6,9} else {2,7,11,12,16,20}

private def classification (o : Fin 9) (i j k l m n : ℤ) : Prop :=
  let A := firstTotal o i j k
  let B := secondTotal o k l m n
  let C := offsets o i j k l m n
  (16 : ℤ) ∣ A+3*B →
    (i=0 ∧ j=0 ∧ k=0 ∧ l=0 ∧ m=0 ∧ n=0) ∨
    (A=0 ∧ B=0 ∧ C≠0) ∨
    (A= -3*B ∧ (B= -1 ∨ B=1) ∧ -B*C ∈ options o)

private instance (o : Fin 9) (i j k l m n : ℤ) : Decidable (classification o i j k l m n) := by
  unfold classification
  infer_instance

private def digit (x : Fin 3) : ℤ := (x.val : ℤ)-1

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1500000 in
private theorem checked : ∀ (o : Fin 9) (i j k l m n : Fin 3),
    classification o (digit i) (digit j) (digit k) (digit l) (digit m) (digit n) := by
  decide +kernel

private lemma to_digit {z : ℤ} (h : Sign z) : ∃ i : Fin 3, digit i = z := by
  rcases h with rfl | rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩

private theorem classify (o : Fin 9) {i j k l m n : ℤ}
    (hi : Sign i) (hj : Sign j) (hk : Sign k) (hl : Sign l) (hm : Sign m) (hn : Sign n) :
    classification o i j k l m n := by
  obtain ⟨i', rfl⟩ := to_digit hi
  obtain ⟨j', rfl⟩ := to_digit hj
  obtain ⟨k', rfl⟩ := to_digit hk
  obtain ⟨l', rfl⟩ := to_digit hl
  obtain ⟨m', rfl⟩ := to_digit hm
  obtain ⟨n', rfl⟩ := to_digit hn
  exact checked o i' j' k' l' m' n'

def rowFree (u v e : ℤ) (o : Fin 9) : Prop :=
  SixFree (u+positions o 0*e) (u+positions o 1*e)
    ((if o.val < 7 then v else u)+positions o 2*e)
    (v+positions o 3*e) (v+positions o 4*e) (v+positions o 5*e)

private theorem forced (o : Fin 9) {u v e r : ℤ} (he : e ≠ 0)
    (hr : IsCoprime (16 : ℤ) r) (hu : 16 ∣ u-r) (hv : 16 ∣ v-3*r) (hs : 16 ∣ e)
    (h : ¬ rowFree u v e o) : ∃ p ∈ options o, v-3*u=p*e := by
  by_contra! hnone
  apply h
  intro i j k l m n hi hj hk hl hm hn hsum
  let A := firstTotal o i j k
  let B := secondTotal o k l m n
  let C := offsets o i j k l m n
  have eqn : A*u+B*v+C*e=0 := by
    dsimp [A, B, C, firstTotal, secondTotal, offsets]
    by_cases hrow : o.val < 7
    · simp only [hrow, ite_true] at hsum ⊢
      linear_combination hsum
    · simp only [hrow, ite_false] at hsum ⊢
      linear_combination hsum
  obtain hz | hb | hp := classify o hi hj hk hl hm hn (progression_residue hr hu hv hs eqn)
  · exact hz
  · obtain ⟨hA,hB,hC⟩ := hb
    change A=0 at hA
    change B=0 at hB
    change C≠0 at hC
    simp only [hA,hB,zero_mul,zero_add] at eqn
    exact ((mul_ne_zero hC he) eqn).elim
  · obtain ⟨hA,hB,hC⟩ := hp
    change A= -3*B at hA
    change B= -1 ∨ B=1 at hB
    change -B*C ∈ options o at hC
    exfalso
    apply hnone (-B*C) hC
    rcases hB with hB|hB
    · rw [hA,hB] at eqn
      rw [hB]
      linear_combination -eqn
    · rw [hA,hB] at eqn
      rw [hB]
      linear_combination eqn

/-- All eight normalized shapes give an ordinarily dissociated six-tuple.
The last shape uses one of two explicit choices of triples. -/
theorem eight_shapes {u v e r : ℤ} (he : e ≠ 0) (hr : IsCoprime (16 : ℤ) r)
    (hu : 16 ∣ u-r) (hv : 16 ∣ v-3*r) (hs : 16 ∣ e) :
    (∀ o : Fin 9, o.val < 7 → rowFree u v e o) ∧
      (rowFree u v e 7 ∨ rowFree u v e 8) := by
  constructor
  · intro o ho
    by_contra h
    obtain ⟨p,hp,_⟩ := forced o he hr hu hv hs h
    simp only [options, ho, ite_true, Finset.notMem_empty] at hp
  · by_contra! h
    obtain ⟨p,hp,hp'⟩ := forced 7 he hr hu hv hs h.1
    obtain ⟨q,hq,hq'⟩ := forced 8 he hr hu hv hs h.2
    have hprod : (p-q)*e=0 := by linear_combination hq' - hp'
    have heq := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right he)
    subst q
    norm_num [options] at hp hq
    omega

#print axioms possible_odd_positions
#print axioms positions_mem
#print axioms eight_shapes

end Erdos963AdjacentHexagon.Reverse
