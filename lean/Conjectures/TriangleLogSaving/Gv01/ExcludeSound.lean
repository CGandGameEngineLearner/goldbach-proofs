import Conjectures.TriangleLogSaving.Gv01.Step

namespace GV01

theorem Fits.no_exclude {n r : ℕ} {f g : ℕ → ℕ} (h : Fits n r f g)
    (hn : n ≤ 62) (hf : ∀ i, f i ≤ 1) (hg : ∀ i, g i ≤ 1) :
    exclude n r = false := by
  induction n generalizing r f g with
  | zero => rfl
  | succ n ih =>
    have h0 := h.first hf hg
    have ht : ¬ (8 ≤ n ∧ 9162596898 < r % 68719476736) :=
      fun hu => (h.test hf hg (by omega)).not_gt hu.2
    have step (c : ℕ) (hc : c + hX16 * f 0 + hY16 * g 0 ≡ 0 [MOD 16^62]) :
        exclude n ((r+c)/16) = false :=
      ih (h.step hn c hc) (by omega) (fun i => hf (i+1)) (fun i => hg (i+1))
    rw [exclude,ite_eq_right ht,h0]
    have hf0 := hf 0
    have hg0 := hg 0
    rcases (show f 0 = 0 ∨ f 0 = 1 by omega) with H|H <;>
      rcases (show g 0 = 0 ∨ g 0 = 1 by omega) with J|J <;> rw [H,J]
    · exact step 0 (by rw [H,J]; rfl)
    · have hn' := step cy16 (by rw [H,J]; rfl)
      simp [hn']
    · have hn' := step cx16 (by rw [H,J]; rfl)
      simp [hn']
    · exact step cz16 (by rw [H,J]; rfl)

theorem review_contra {d n X Y : ℕ} {f g : ℕ → ℕ}
    (hn : n ≤ 62) (hp : 0 < min d n)
    (hd : ¬ (d = 11 ∨ d = 24)) (hf : ∀ i, f i ≤ 1) (hg : ∀ i, g i ≤ 1)
    (hs : X % 16 = f 0) (ht : Y % 16 = g 0) (hne : f 0 ≠ g 0)
    (h : Fits (min d n) (X * hY16 + Y * hX16) f g)
    (hok : review d n X Y = true) : False := by
  have hxy : X % 16 ≠ Y % 16 := by omega
  rw [review,ite_eq_right hd,ite_eq_right hxy] at hok
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [hm,Nat.succ_sub_one] at hok
  rw [hm] at h
  have hm' : m+1 ≤ 62 := by omega
  have hc : (if X % 16 = 1 then cx16 else cy16) + hX16 * f 0 + hY16 * g 0 ≡
      0 [MOD 16^62] := by
    have hf0 := hf 0
    have hg0 := hg 0
    by_cases hi : X % 16 = 1
    · rw [ite_eq_left hi,show f 0 = 1 by omega,show g 0 = 0 by omega]
      rfl
    · rw [ite_eq_right hi,show f 0 = 0 by omega,show g 0 = 1 by omega]
      rfl
  have hab := (h.step hm' _ hc).no_exclude (by omega) (fun i => hf (i+1)) (fun i => hg (i+1))
  rw [hab] at hok
  contradiction

end GV01
