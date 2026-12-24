import Conjectures.TriangleLogSaving.Ny04.Algebra

namespace XFour
open Finset
namespace Exceptional

/- On the two erased coordinates rows 171 and 175 are -2 times the
   two coordinate vectors. Subtract those components from three other
   null rows, with a common adjustment to handle all triples at once. -/
private def W (j i : ℕ) : ℤ :=
  2 * (adj j i + adj 172 i + adj 173 i + adj 174 i) +
    adj j 31 * adj 171 i + adj j 138 * adj 175 i

private def det (i j k : ℕ) : ℤ :=
  W 176 i * (W 177 j * W 178 k - W 177 k * W 178 j) -
  W 176 j * (W 177 i * W 178 k - W 177 k * W 178 i) +
  W 176 k * (W 177 i * W 178 j - W 177 j * W 178 i)

/- Three byte indices per point. The check compares the decoded triple
   to the actual incidence column before testing its determinant. -/
private def codes : List ℕ :=
  [7452,7708,11227677,11292446,8223,8479,11426848,11500065,8994,9250,
   8870179,10705444,9765,10021,9722662,9801255,10536,10792,8084777,11361834,
   11307,10444587,9002540,11821,10783277,10841134,12335,10127151,10181936,12849,
   10910257,8153138,13363,11435571,11559220,13877,10194741,9462326,14391,10514231,
   8351800,14905,11504441,11429434,15419,11231291,9527100,15933,9852221,9131582,
   16447,9918783,9198400,16961,10780737,10703426,17475,11040323,7824196,17989,
   10710341,7761478,18503,10119495,7891528,19017,10252105,8548426,19531,10190411,
   10312780,20045,11303245,11360078,11621200,11686993,9859663,10187600,10122321,9929552,
   10256975,11106386,11371859,10586450,10652500,9925975,9729112,10779480,10976598,11566167,
   10518613,11305304,11632470,11438677,11701592,11433562,10845275,11172698,11106905,11372635,
   9603417,9669978,9665632,11697503,9732189,9993820,10649438,10584416,11568989,10521948,
   10718047,11635808,9867358,10063712,11237476,10059619,9929058,10256481,10388325,10977892,
   9995617,11306597,11700322,9735013,9801060,11045219,11177057,10916193,11505508,11636325,
   10646374,11239526,11567463,11110503,10455655,10391655,10128998,7959403,7762536,10450025,
   10581354,11499369,11042153,11631467,10846568,10714986,10389098,10323307,10193000,11175786,
   10980456,10915177,11111275,7894124,7828845,9991022,9600366,11303532,10976876,10912109,
   9733228,9799277,11171697,11630960,11696239,10323057,10782833,9931887,10849648,11569521,
   9998705]

private def test (x : ℕ) : Prop :=
  let T := pts x ∩ K
  let v := codes.getD x 0
  let i := v % 256
  let j := v / 256 % 256
  let k := v / 65536
  T.card = 3 → Disjoint T {31,138} →
    T = {i,j,k} ∧ i < j ∧ j < k ∧ det i j k ≠ 0

private instance (x : ℕ) : Decidable (test x) := by
  unfold test
  dsimp only
  infer_instance

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
private lemma tested : ∀ x ∈ D, test x := by decide +kernel

private lemma getTriple (x : ℕ) (hx : x ∈ D) (hc : (through x).card = 3)
    (hd : Disjoint (through x) {31,138}) :
    ∃ i j k, through x = {i,j,k} ∧ i < j ∧ j < k ∧ det i j k ≠ 0 := by
  have ht : through x = pts x ∩ K := by
    rw [← ptsOK x hx]
    ext i
    simp only [through,mem_filter,mem_inter]
    exact ⟨fun q => ⟨⟨mem_range.mpr (mem_Ico.mp q.1).2,q.2⟩,q.1⟩,fun q => ⟨q.2,q.1.2⟩⟩
  rw [ht] at hc hd ⊢
  exact ⟨_,_,_,tested x hx hc hd⟩

private lemma nullSum (d : ℕ → ℝ) (j : ℕ) (lo : 171 ≤ j) (hi : j < 179) :
    ∑ i ∈ I, (adj j i : ℝ) * sc d (r i) = 0 := by
  rw [expand_sum adj ptsOK mat d j (mem_range.mpr hi),
    ite_eq_right (show j ∉ D from fun q => (not_lt_of_ge lo) (mem_range.mp q))]

private lemma maskedSum (d : ℕ → ℝ) (j : ℕ) (lo : 176 ≤ j) (hi : j < 179) :
    ∑ i ∈ I, (W j i : ℝ) * (if i ∈ ({31,138} : Finset ℕ) then 0 else sc d (r i)) = 0 := by
  have vanish : ∀ j ∈ Ico 176 179, ∀ i ∈ ({31,138} : Finset ℕ), W j i = 0 := by decide +kernel
  have tm (i : ℕ) (_hi : i ∈ I) :
      (W j i : ℝ) * (if i ∈ ({31,138} : Finset ℕ) then 0 else sc d (r i)) =
        2 * ((adj j i : ℝ) * sc d (r i) + (adj 172 i : ℝ) * sc d (r i) +
          (adj 173 i : ℝ) * sc d (r i) + (adj 174 i : ℝ) * sc d (r i)) +
        (adj j 31 : ℝ) * ((adj 171 i : ℝ) * sc d (r i)) +
        (adj j 138 : ℝ) * ((adj 175 i : ℝ) * sc d (r i)) := by
    have eq : (W j i : ℝ) * (if i ∈ ({31,138} : Finset ℕ) then 0 else sc d (r i)) =
        (W j i : ℝ) * sc d (r i) := by
      split
      · next h => simp [vanish j (mem_Ico.mpr ⟨lo,hi⟩) i h]
      · rfl
    rw [eq]
    simp only [W, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    ring
  rw [sum_congr rfl tm]
  simp only [sum_add_distrib, ← mul_sum]
  rw [nullSum d j (by omega) hi, nullSum d 172 (by decide) (by decide),
    nullSum d 173 (by decide) (by decide), nullSum d 174 (by decide) (by decide),
    nullSum d 171 (by decide) (by decide), nullSum d 175 (by decide) (by decide)]
  ring

private lemma reduce (x : ℕ) (hx : x ∈ D) (hc : (through x).card = 3)
    (hd : Disjoint (through x) {31,138}) (d : ℕ → ℝ)
    (eq : ∀ i ∈ (I \ {31,138}) \ through x, sc d (r i) = 0) :
    ∀ i ∈ I \ {31,138}, sc d (r i) = 0 := by
  obtain ⟨i,j,k,ht,ij,jk,nd⟩ := getTriple x hx hc hd
  let s := fun t : ℕ => if t ∈ ({31,138} : Finset ℕ) then (0 : ℝ) else sc d (r t)
  have sub : ({i,j,k} : Finset ℕ) ⊆ I := by
    rw [← ht]
    exact fun _ q => mem_range.mpr (mem_Ico.mp (mem_filter.mp q).1).2
  have hi : i ∈ I := sub (by simp)
  have hj : j ∈ I := sub (by simp)
  have hk : k ∈ I := sub (by simp)
  have hs : ∀ t ∈ I, s t ≠ 0 → t ∈ ({i,j,k} : Finset ℕ) := by
    intro t hI ne
    rw [← ht]
    by_contra no
    apply ne
    dsimp only [s]
    split
    · rfl
    · next he => exact eq t (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hI,he⟩,no⟩)
  have tripleEq (u : ℕ) (l : 176 ≤ u) (h : u < 179) :=
    triple s hi hj hk ij jk hs (W u) (maskedSum d u l h)
  have nz : (det i j k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr nd
  simp only [det,Int.cast_add,Int.cast_sub,Int.cast_mul] at nz
  obtain ⟨zi,zj,zk⟩ := nonsingular _ _ _ _ _ _ _ _ _ _ _ _ nz
    (tripleEq 176 (by decide) (by decide))
    (tripleEq 177 (by decide) (by decide))
    (tripleEq 178 (by decide) (by decide))
  intro u hu
  obtain ⟨hI,hE⟩ := mem_sdiff.mp hu
  have su : s u = 0 := by
    by_contra ne
    have incl := hs u hI ne
    simp only [mem_insert,mem_singleton] at incl
    rcases incl with rfl|rfl|rfl
    · exact ne zi
    · exact ne zj
    · exact ne zk
  exact (ite_eq_right hE : s u = sc d (r u)).symm.trans su

private lemma close (d : ℕ → ℝ) (eq : ∀ i ∈ I \ {31,138}, sc d (r i) = 0) :
    ∀ i ∈ I, sc d (r i) = 0 := by
  have eI : ({31,138} : Finset ℕ) ⊆ I := by decide
  have rel (j : ℕ) (lo : 171 ≤ j) (hi : j < 179) :
      (adj j 31 : ℝ) * sc d (r 31) + (adj j 138 : ℝ) * sc d (r 138) = 0 := by
    have h := nullSum d j lo hi
    rw [← sum_subset eI] at h
    · rw [sum_insert (by decide),sum_singleton] at h
      exact h
    · intro u hu no
      rw [eq u (mem_sdiff.mpr ⟨hu,no⟩),mul_zero]
  have a := rel 171 (by decide) (by decide)
  have b := rel 175 (by decide) (by decide)
  rw [show adj 171 31 = -2 by decide +kernel,show adj 171 138 = 0 by decide +kernel] at a
  rw [show adj 175 31 = 0 by decide +kernel,show adj 175 138 = -2 by decide +kernel] at b
  norm_num at a b
  intro u hu
  by_cases he : u ∈ ({31,138} : Finset ℕ)
  · simp only [mem_insert,mem_singleton] at he
    rcases he with rfl|rfl <;> linarith
  · exact eq u (mem_sdiff.mpr ⟨hu,he⟩)

end Exceptional

lemma exceptional (x : ℕ) (hx : x ∈ D) (hc : (through x).card = 3)
    (hd : Disjoint (through x) {31,138}) (a b : ℕ → ℝ) (h : hit {31,138} a b)
    (eq : ∀ i ∈ (I \ {31,138}) \ through x, sc a (r i) = sc b (r i)) : False := by
  let d := fun y => a y - b y
  have ze (i : ℕ) (hi : i ∈ (I \ {31,138}) \ through x) : sc d (r i) = 0 := by
    rw [← sub_eq_zero.mpr (eq i hi)]
    unfold sc
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    dsimp only [d]
    split <;> ring
  have dz := inject d (Exceptional.close d (Exceptional.reduce x hx hc hd d ze))
  exact h.2.2.1 (fun y hy => sub_eq_zero.mp (dz y hy))

end XFour
