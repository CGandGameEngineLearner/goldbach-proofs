import Conjectures.TriangleLogSaving.Ow03.Obstructions

namespace OW03
open PairErasure Finset OV01 OV03 OW02
namespace Erased

private theorem member {ts : List Trio} {n : ℕ} (h : (bitmap ts).testBit n = true) :
    ∃ t ∈ ts, indexOf t = n := by
  induction ts with
  | nil => simp [bitmap] at h
  | cons a ts ih =>
    change ((2 ^ indexOf a) ||| bitmap ts).testBit n = true at h
    rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at h
    rcases h with h|h
    · exact ⟨a,List.mem_cons_self,h⟩
    · obtain ⟨t,ht,e⟩ := ih h
      exact ⟨t,List.mem_cons_of_mem _ ht,e⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
theorem extract {b c d : ℕ} (hc : c < 42) (hd : d < 42)
    (bad : obstructed b c d = true) :
    ∃ s : Direction, Valid s ∧ Allows s b ∧ Allows s c ∧ Allows s d := by
  rw [certified] at bad
  obtain ⟨⟨a,g,h⟩,ht,eq⟩ := member bad
  obtain ⟨p,hp,mem⟩ := List.mem_flatMap.mp ht
  have check := List.all_eq_true.mp checked p hp
  rw [audit,Bool.and_eq_true,decide_eq_true_eq] at check
  have ok := of_decide_eq_true (List.all_eq_true.mp check.2 (a,g,h) mem)
  change g < 42 ∧ h < 42 ∧ Allows p.1 a ∧ Allows p.1 g ∧ Allows p.1 h at ok
  change 42 * (42 * a + g) + h = 42 * (42 * b + c) + d at eq
  obtain ⟨hg,hh,r⟩ := ok
  have ea : a = b := by omega
  have eg : g = c := by omega
  have eh : h = d := by omega
  rw [ea,eg,eh] at r
  exact ⟨p.1,check.1,r⟩

/- The four entries of the direction specify readings, with repeated
   indices interpreted additively. The erasure entry remains nonzero. -/
def signal (s : Direction) (i : ℕ) : ℤ :=
  (if i = s.i then s.x else 0) + (if i = s.j then s.y else 0) +
  (if i = s.k then s.u else 0) + (if i = s.e then s.v else 0)

private lemma expand {s : Direction} (vs : Valid s) (g : Vec) :
    ∑ i ∈ I, g i * signal s i = dot s g := by
  obtain ⟨hi,hj,hk,he,_⟩ := vs
  simp only [signal,dot,mul_add,mul_ite,mul_zero,sum_add_distrib,sum_ite_eq',
    hi,hj,hk,he,ite_true]

private lemma nonzero {s : Direction} (vs : Valid s) : signal s s.e ≠ 0 := by
  obtain ⟨_,_,_,_,ni,nj,nk,nv,_⟩ := vs
  have u : (if s.e = s.k then s.u else 0) = 0 := by
    rcases nk with nk|nk
    · exact ite_eq_right nk.symm
    · simp [nk]
  simp only [signal,ite_eq_right ni.symm,ite_eq_right nj.symm,u,ite_true,zero_add,nv,ne_eq,not_false_eq_true]

set_option maxRecDepth 8192 in
private lemma get_dir {s : Direction} (vs : Valid s) :
    ∃ f : ℕ → ℝ, ∀ i ∈ I, lin f i = (signal s i : ℝ) := by
  apply realize
  intro q hq
  have eq : ∑ i ∈ I, z q i * signal s i = 0 :=
    (expand vs (z q)).trans (vs.2.2.2.2.2.2.2.2.1 q hq)
  exact_mod_cast eq

set_option maxRecDepth 8192 in
set_option maxHeartbeats 900000 in
private lemma new_zero {s : Direction} (vs : Valid s)
    {f : ℕ → ℝ} (hf : ∀ i ∈ I, lin f i = (signal s i : ℝ))
    {b : ℕ} (hb : b < 42) (z : dot s (valR b) = 0) : obs (w b) f = 0 := by
  have r : ∑ i ∈ I, OU02.value (w b) i * signal s i = 0 := by
    have heq : ∑ i ∈ I, OU02.value (w b) i * signal s i =
        ∑ i ∈ I, valR b i * signal s i := by
      apply sum_congr rfl
      intro i hi
      rw [valR,response_eq b hi]
    exact heq.trans ((expand vs _).trans z)
  have eq : ∑ i ∈ I, (OU02.value (w b) i : ℝ) * lin f i = 0 := by
    have aux : ∑ i ∈ I, (OU02.value (w b) i : ℝ) * lin f i =
        ∑ i ∈ I, (OU02.value (w b) i : ℝ) * (signal s i : ℝ) := by
      exact sum_congr rfl (fun i hi => by rw [hf i hi])
    rw [aux]
    exact_mod_cast r
  rw [pairing (fix_sub (fix_mem (mem_range.mpr hb)))] at eq
  exact (mul_eq_zero.mp eq).resolve_left (by norm_num)

private lemma center {s : Direction} (vs : Valid s) (f : ℕ → ℝ) :
    ∃ m : ℕ → ℝ, (∀ x ∈ D, |f x| < m x) ∧
      obs (row s.i) m = 0 ∧ obs (row s.j) m = 0 ∧
      (s.k = s.e ∨ obs (row s.k) m = 0) ∧ (s.a = 42 ∨ obs (w s.a) m = 0) := by
  obtain ⟨hi,hj,hk,_,_,_,_,_,_,r⟩ := vs
  rcases r with ⟨ha,p⟩|⟨ke,p⟩
  · obtain ⟨m,dom,a,b,c⟩ := center_three (center3_bits hi hj hk p) f
    exact ⟨m,dom,a,b,Or.inr c,Or.inl ha⟩
  · obtain ⟨m,dom,a,b,c⟩ := center_three (balanced_bits p) f
    exact ⟨m,dom,a,b,Or.inl ke,Or.inr c⟩

/- At every surviving reading, either the center vanishes and its sign
   flips, or the direction vanishes and the reading stays fixed. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private lemma collide {s : Direction} (vs : Valid s)
    {b c d : ℕ} (hb : b < 42) (hc : c < 42) (hd : d < 42)
    (sb : Allows s b) (sc : Allows s c) (sd : Allows s d) :
    ¬ Robust (stock b c d) := by
  obtain ⟨f,hf⟩ := get_dir vs
  obtain ⟨m,dom,mi,mj,mk,ma⟩ := center vs f
  have he := vs.2.2.2.1
  have pos : Pos (fun x => m x + f x) :=
    fun x hx => neg_lt_iff_pos_add'.mp (abs_lt.mp (dom x hx)).1
  have neg : Pos (fun x => m x - f x) :=
    fun x hx => sub_pos.mpr (abs_lt.mp (dom x hx)).2
  have fixed {t : ℕ} (ht : t < 42) (st : Allows s t) : obs (w t) m = 0 ∨ obs (w t) f = 0 := by
    rcases st with eq|z
    · rw [eq]
      exact Or.inl (ma.resolve_left (fun h => ht.ne (eq.trans h)))
    · exact Or.inr (new_zero vs hf ht z)
  have zero (U : Finset ℕ) (hu : U ∈ (M ∪ stock b c d).erase (row s.e)) :
      obs U m = 0 ∨ obs U f = 0 := by
    obtain ⟨ne,hU⟩ := mem_erase.mp hu
    rcases mem_union.mp hU with old|added
    · obtain ⟨t,ht,rfl⟩ := mem_image.mp old
      have nte : t ≠ s.e := fun h => ne (congrArg row h)
      by_cases ti : t = s.i
      · rw [ti]
        exact Or.inl mi
      by_cases tj : t = s.j
      · rw [tj]
        exact Or.inl mj
      by_cases tk : t = s.k
      · rw [tk]
        exact Or.inl (mk.resolve_left (fun ke => nte (tk.trans ke)))
      right
      change lin f t = 0
      rw [hf t ht]
      simp [signal,ti,tj,tk,nte]
    · rw [stock,mem_insert,mem_insert,mem_singleton] at added
      rcases added with rfl|rfl|rfl
      · exact fixed hb sb
      · exact fixed hc sc
      · exact fixed hd sd
  intro un
  have eq : ∀ x ∈ D, m x + f x = m x - f x := by
    apply un (row s.e) (mem_union_left _ (mem_image_of_mem _ he)) _ _ pos neg
    intro U hu
    rw [obs_plus,obs_minus]
    rcases zero U hu with z|z <;> rw [z] <;> ring
  have hn : lin f s.e ≠ 0 := by
    rw [hf s.e he]
    exact_mod_cast nonzero vs
  apply hn
  unfold lin
  apply sum_eq_zero
  intro x hx
  rw [show f x = 0 by linarith only [eq x hx]]
  simp

end Erased

set_option maxRecDepth 8192 in
theorem failure {b c d : ℕ} (bc : b < c) (cd : c < d) (hd : d < 42)
    (hel : eligible b c d = true) (bad : obstructed b c d = true) : ¬ Robust (stock b c d) := by
  have _ := hel
  have hc := cd.trans hd
  obtain ⟨s,vs,sb,sc,sd⟩ := Erased.extract hc hd bad
  exact Erased.collide vs (bc.trans hc) hc hd sb sc sd

end OW03
