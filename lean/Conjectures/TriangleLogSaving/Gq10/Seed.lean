import Conjectures.TriangleLogSaving.Gq10.Proto
open Finset
namespace DenseQ

private lemma wheelMem {p : ℕ} (hp : p.Prime) (hd : p ∣ wheel) : p ∈ (300:ℕ).primesLE := by
  obtain ⟨q,hq,h⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
  rwa [← (Nat.prime_dvd_prime_iff_eq hp (Nat.mem_primesLE.mp hq).2).mp h] at hq

private lemma wheelDvd {p : ℕ} (hp : p ∈ (300:ℕ).primesLE) : p ∣ wheel :=
  dvd_prod_of_mem (fun x => x) hp

private lemma adjust (m : ℤ) (a : ℕ → ℤ) :
    ∃ z : ℤ, |z-m| ≤ (wheel:ℤ) ∧ ∀ p ∈ (300:ℕ).primesLE, z ≡ a p [ZMOD p] := by
  let f (p : ℕ) := ((a p - m) % p).toNat
  have hn : ∀ i ∈ (300:ℕ).primesLE, id i ≠ 0 :=
    fun i hi => (Nat.mem_primesLE.mp hi).2.ne_zero
  have hc : Set.Pairwise (↑(300:ℕ).primesLE : Set ℕ) (fun i j => (id i).Coprime (id j)) := by
    intro i hi j hj h
    exact (Nat.coprime_primes (Nat.mem_primesLE.mp hi).2 (Nat.mem_primesLE.mp hj).2).mpr h
  let k := Nat.chineseRemainderOfFinset f id (300:ℕ).primesLE hn hc
  have hk : k.val < wheel := Nat.chineseRemainderOfFinset_lt_prod f id hn hc
  refine ⟨m+k.val, by rw [abs_le]; omega, ?_⟩
  intro p hp
  have h : (k.val:ℤ) ≡ (f p:ℤ) [ZMOD p] := Int.natCast_modEq_iff.mpr (k.property p hp)
  have h' : (f p:ℤ) ≡ a p - m [ZMOD p] := by
    unfold f Int.ModEq
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.ne_zero)),
      Int.emod_emod]
  have e := (h.trans h').add_left m
  rwa [show m + (a p - m) = a p by ring] at e

private def sr (b : ℤ) (p : ℕ) : ℤ :=
  if p = 5 then if b % 5 = 1 ∨ b % 5 = 4 then -2*b else 0 else 0

private def xr (b : ℤ) (p : ℕ) (j : ℕ) : ℤ :=
  if p = 5 then if j = 4 then 4 else 1 else if b ≡ 1 [ZMOD p] then -1 else 1

private lemma avoid (b : ℤ) (hb : b % 2 = 0) (p : ℕ) (hp : p.Prime) (j : ℕ) :
    let x := xr b p j
    let s := sr b p
    ¬(p:ℤ) ∣ x+s ∧ ¬(p:ℤ) ∣ x + -s ∧ ¬(p:ℤ) ∣ b-s-x ∧ ¬(p:ℤ) ∣ x := by
  dsimp only [xr, sr]
  by_cases h : p = 5
  · subst p
    norm_num
    split_ifs <;> omega
  simp only [h, ↓reduceIte, sub_zero, neg_zero, add_zero]
  have hu : ¬(p:ℤ) ∣ 1 := by exact_mod_cast hp.not_dvd_one
  split
  next he =>
    have h2 : p ≠ 2 := by
      rintro rfl
      norm_num [Int.ModEq,hb] at he
    have hn : ¬(p:ℤ) ∣ 2 := by
      exact_mod_cast fun hd => h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
    have hc : b - -1 ≡ 2 [ZMOD p] := by
      convert he.sub_right (-1) using 1
      norm_num
    exact ⟨by simpa using hu, by simpa using hu, mt hc.dvd_iff.mp hn, by simpa using hu⟩
  next he => exact ⟨hu,hu,fun hd => he (Int.modEq_iff_dvd.mpr hd).symm,hu⟩

private def target (b : ℤ) (i : Fin 12) (p : ℕ) : ℤ :=
  if i = 1 then sr b p else if i.val < 5 then 0 else xr b p (i.val-5)

private lemma initSeed (w : V) (b : ℤ) (hb : b % 2 = 0)
    (hh : ∀ p ∈ (300:ℕ).primesLE, H w ≡ b - sr b p [ZMOD p])
    (hw : ∀ i : Fin 12, i ≠ 0 → ∀ p ∈ (300:ℕ).primesLE, w i ≡ target b i p [ZMOD p]) :
    Init w := by
  have hs (p) (hp : p ∈ (300:ℕ).primesLE) : S w ≡ sr b p [ZMOD p] := by
    simpa only [S, target, ↓reduceIte] using hw 1 (by decide) p hp
  have hd (p) (hp : p ∈ (300:ℕ).primesLE) (i) : D w i ≡ 0 [ZMOD p] := by
    fin_cases i
    · exact Int.ModEq.refl _
    · exact hw 2 (by decide) p hp
    · exact hw 3 (by decide) p hp
    · exact hw 4 (by decide) p hp
  have hr (p) (hp : p ∈ (300:ℕ).primesLE) (j : Fin 10) :
      row w j ≡ xr b p (groupOf j).val [ZMOD p] := by
    have hx (k : Fin 7) : X w k ≡ xr b p k.val [ZMOD p] := by
      simpa only [X, target, show (⟨k.val+5, by omega⟩ : Fin 12) ≠ 1 by
        intro he; have := congrArg Fin.val he; simp at this, Nat.not_lt.mpr (Nat.le_add_left 5 k.val),
        ↓reduceIte, Nat.add_sub_cancel] using hw ⟨k.val+5, by omega⟩ (by simp) p hp
    have he : extra w j ≡ 0 [ZMOD p] := by
      fin_cases j
      all_goals first
        | exact Int.ModEq.refl _
        | exact hd p hp 1
        | exact (show D w 1 + D w 2 ≡ 0 [ZMOD p] by
            simpa only [add_zero] using (hd p hp 1).add (hd p hp 2))
        | exact (show 2*D w 3 ≡ 0 [ZMOD p] by
            simpa only [mul_zero] using (hd p hp 3).mul_left 2)
    simpa only [row, add_zero] using (hx (groupOf j)).add he
  have h5 : 5 ∈ (300:ℕ).primesLE := Nat.mem_primesLE.mpr ⟨by decide, by decide⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨j,i⟩ p hp hdv
    have hm := wheelMem hp hdv
    obtain ⟨ha,hc,he,hx⟩ := avoid b hb p hp (groupOf j).val
    have ht (h : i ≠ 0) (h' : i ≠ 1) (h'' : i ≠ 2) : tag w i ≡ 0 [ZMOD p] := by
      have neg (k) : -D w k ≡ 0 [ZMOD p] := by
        simpa only [neg_zero] using (hd p hm k).neg
      fin_cases i <;> first | contradiction | exact Int.ModEq.refl _ | exact hd p hm 1 | exact hd p hm 2 | exact hd p hm 3 | exact neg 1 | exact neg 2 | exact neg 3
    by_cases hi : i = 2
    · subst i
      exact mt ((hh p hm).sub (hr p hm j)).dvd_iff.mp he
    simp only [test, hi, ↓reduceIte]
    by_cases h0 : i = 0
    · subst i
      exact mt ((hr p hm j).add (hs p hm)).dvd_iff.mp ha
    by_cases h1 : i = 1
    · subst i
      exact mt ((hr p hm j).add (hs p hm).neg).dvd_iff.mp hc
    have eq := (hr p hm j).add (ht h0 h1 hi)
    rw [add_zero] at eq
    exact mt eq.dvd_iff.mp hx
  · have h2 : 2 ∈ (300:ℕ).primesLE := Nat.mem_primesLE.mpr ⟨by decide, by decide⟩
    have eq := (hh 2 h2).add (hs 2 h2)
    rw [sub_add_cancel] at eq
    exact eq.eq.trans hb
  · intro i
    exact (hd 5 h5 i).eq
  · intro j
    refine (hr 5 h5 j).eq.trans ?_
    fin_cases j <;> rfl

theorem seed {T : ℕ} (ht : wheel ≤ T) (b : ℤ) (hb : b % 2 = 0)
    (hnear : |b - 2001000000000*(T:ℤ)| ≤ 5000*(T:ℤ)) :
    ∃ v : V, ValidBase T v ∧ H v + S v = b := by
  choose u hu hr using fun i => adjust (model T i) (target b i)
  let v : V := fun i => if i = 0 then b - u 1 else u i
  have ev (i : Fin 12) (hi : i ≠ 0) : v i = u i := by simp [v,hi]
  have e0 : v 0 = b - u 1 := rfl
  refine ⟨v, ⟨?_, ?_⟩, sub_add_cancel b (u 1)⟩
  · intro i
    by_cases hi : i = 0
    · subst i
      rw [e0]
      have e := hu 1
      change |u 1 - (1000000000*(T:ℤ)+6)| ≤ (wheel:ℤ) at e
      change |b - u 1 - (20*(100000000000*(T:ℤ))+6)| ≤ 10000*(T:ℤ)
      have h2 : 2 ∣ wheel := wheelDvd (Nat.mem_primesLE.mpr ⟨by decide, by decide⟩)
      have hw : 0 < wheel := prod_pos fun p hp => (Nat.mem_primesLE.mp hp).2.pos
      have := Nat.le_of_dvd hw h2
      rw [abs_le] at e hnear ⊢
      omega
    rw [ev i hi]
    exact (hu i).trans (by omega)
  · intro w hw
    have eq (i : Fin 12) (p) (hp : p ∈ (300:ℕ).primesLE) :
        w i ≡ v i [ZMOD p] :=
      (Int.modEq_iff_dvd.mpr ((show (p:ℤ) ∣ wheel by exact_mod_cast wheelDvd hp).trans (hw i))).symm
    apply initSeed w b hb
    · intro p hp
      refine (eq 0 p hp).trans ?_
      rw [e0]
      exact (hr 1 p hp).sub_left b
    · intro i hi p hp
      refine (eq i p hp).trans ?_
      rw [ev i hi]
      exact hr i p hp

end DenseQ
