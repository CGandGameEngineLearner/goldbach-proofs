import Mathlib

private theorem reindex (ch : ℕ → Prop) (d a b n : ℕ) (hd : 0 < d) (ha : a < d)
    (hb : b < d) (hn : n % d = (a+b) % d) :
    (∃ p q, ch p ∧ ch q ∧ p+q=n ∧ p%d=a ∧ q%d=b) ↔
    ∃ i ∈ Finset.range (n/d+1), i+(a+b)/d ≤ n/d ∧ ch (d*i+a) ∧ ch (d*(n/d-i-(a+b)/d)+b) := by
  have pair_sum (i j : ℕ) : d*i+a+(d*j+b) = d*(i+j+(a+b)/d)+(a+b)%d := by
    nlinarith only [Nat.div_add_mod (a+b) d]
  have recover (i : ℕ) {r : ℕ} (hr : r < d) : (d*i+r)/d = i := by
    rw [Nat.add_comm,Nat.add_mul_div_left _ _ hd,Nat.div_eq_of_lt hr,zero_add]
  constructor
  · rintro ⟨p,q,hp,hq,hs,ap,bq⟩
    have ep : d*(p/d)+a=p := by simpa only [ap] using Nat.div_add_mod p d
    have eq : d*(q/d)+b=q := by simpa only [bq] using Nat.div_add_mod q d
    have hn' := pair_sum (p/d) (q/d)
    rw [ep,eq,hs] at hn'
    have hk : n/d = p/d + q/d + (a+b)/d := by
      rw [hn',recover _ (Nat.mod_lt _ hd)]
    have split_index (i j t k : ℕ) (h : k = i+j+t) : i < k+1 ∧ i+t ≤ k ∧ k-i-t=j := by omega
    obtain ⟨hil,hic,hq'⟩ := split_index _ _ _ _ hk
    refine ⟨p/d,Finset.mem_range.mpr hil,hic,by rwa [ep],?_⟩
    rwa [hq',eq]
  · rintro ⟨i,_,hi,hp,hq⟩
    let j := n/d-i-(a+b)/d
    have hk : i+j+(a+b)/d = n/d := by dsimp [j]; omega
    refine ⟨d*i+a,d*j+b,hp,hq,?_,?_,?_⟩
    · rw [pair_sum,hk,← hn,Nat.div_add_mod]
    · simp [Nat.add_mod, Nat.mod_eq_of_lt ha]
    · simp [Nat.add_mod, Nat.mod_eq_of_lt hb]

theorem Conjectures.Cuts.Task2db010e00ef45789cff35e1c : (by
  classical
  exact let ch := fun p : ℕ => Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2
    let K := fun (d a b k : ℕ) => ((Finset.range (k+1)).filter (fun i => i+(a+b)/d ≤ k ∧ ch (d*i+a) ∧ ch (d*(k-i-(a+b)/d)+b))).Nonempty
    ∀ d a b n : ℕ, 0<d → a<d → b<d → n % d=(a+b) % d →
    ((∃ p q : ℕ, ch p ∧ ch q ∧ p+q=n ∧ p % d=a ∧ q % d=b) ↔ K d a b (n/d))) := by
  classical
  intro ch K d a b n hd ha hb hn
  change _ ↔ ((Finset.range (n/d+1)).filter _).Nonempty
  rw [Finset.filter_nonempty_iff]
  exact reindex ch d a b n hd ha hb hn
