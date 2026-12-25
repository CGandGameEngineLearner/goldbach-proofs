import Mathlib

-- Inline the prior verified GateChoice argument (PR 14449; also BasinGateFamily).

private theorem gateChoiceAux : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let R : ℕ → ℕ → Prop := fun x t => ∃ k : ℕ, Tn k x = t; let g : ℕ → ℕ := fun i => (4 ^ (3 * i + 2) - 1) / 3; ∀ k : ℕ, ∀ S : Finset ℕ, S.card ≤ k → (∀ s ∈ S, 1 < s ∧ s % 2 = 1) → ∃ i : ℕ, i ≤ k ∧ ∀ x : ℕ, R x (g i) → R x 1 ∧ ∀ s ∈ S, ¬ R x s)) := by
  classical
  intro T f R g k S hS hodd
  have hf (n x : ℕ) : f (n+1) x = T (f n x) := rfl
  have hadd (a b x : ℕ) : f (a+b) x = f b (f a x) := by
    induction b with
    | zero => rfl
    | succ b ih => rw [Nat.add_succ, hf, hf, ih]
  have htrans (x y z : ℕ) : R x y → R y z → R x z := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a+b, by rw [hadd, ha, hb]⟩
  have horder (x y z : ℕ) : R x y → R x z → R y z ∨ R z y := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    by_cases hab : a ≤ b
    · exact Or.inl ⟨b-a, by rw [← ha, ← hadd, Nat.add_sub_of_le hab, hb]⟩
    · exact Or.inr ⟨a-b, by rw [← hb, ← hadd, Nat.add_sub_of_le (by omega : b ≤ a), ha]⟩
  have gprop (i : ℕ) : 3*g i+1 = 4^(3*i+2) ∧ 1 < g i ∧ g i % 2 = 1 := by
    induction i with
    | zero => decide
    | succ i ih =>
      have hp : 4^(3*(i+1)+2) = 4^(3*i+2)*64 := by
        rw [show 3*(i+1)+2 = (3*i+2)+3 by omega, pow_add]
        norm_num
      have he : g (i+1) = (4^(3*(i+1)+2)-1)/3 := rfl
      omega
  have ginj : Function.Injective g := by
    apply StrictMono.injective
    apply strictMono_nat_of_lt_succ
    intro i
    have h₁ := (gprop i).1
    have h₂ := (gprop (i+1)).1
    rw [show 3*(i+1)+2 = (3*i+2)+3 by omega, pow_add] at h₂
    norm_num at h₂
    omega
  have hhalve (m : ℕ) : T (2^(m+1)) = 2^m := by
    dsimp [T]
    rw [pow_succ]
    split <;> omega
  have hfirst (i : ℕ) : f 1 (g i) = 2^(6*i+3) := by
    change T (g i) = _
    dsimp [T]
    rw [if_neg (by have h := (gprop i).2.2; omega : g i % 2 ≠ 0), (gprop i).1,
        show (4 : ℕ) = 2^2 by decide, ← pow_mul,
        show 2*(3*i+2) = (6*i+3)+1 by omega, pow_succ]
    omega
  have hfinish (m : ℕ) : f m (2^m) = 1 := by
    induction m with
    | zero => rfl
    | succ m ih =>
      calc
        f (m+1) (2^(m+1)) = f (1+m) (2^(m+1)) := by rw [Nat.add_comm m 1]
        _ = f m (f 1 (2^(m+1))) := hadd 1 m _
        _ = f m (2^m) := congrArg (f m) (hhalve m)
        _ = 1 := ih
  have hpowers (m n : ℕ) : ∃ j : ℕ, f n (2^m) = 2^j := by
    induction n with
    | zero => exact ⟨m, rfl⟩
    | succ n ih =>
      obtain ⟨j, hj⟩ := ih
      rw [hf, hj]
      cases j with
      | zero => exact ⟨1, rfl⟩
      | succ j => exact ⟨j, hhalve j⟩
  have hhit (i : ℕ) : R (g i) 1 := by
    refine ⟨1+(6*i+3), ?_⟩
    rw [hadd, hfirst]
    exact hfinish (6*i+3)
  have hgate (i s : ℕ) (hs : 1 < s) (ho : s % 2 = 1) : R (g i) s → s = g i := by
    rintro ⟨n, hn⟩
    cases n with
    | zero => exact hn.symm
    | succ n =>
      rw [show n+1 = 1+n by omega, hadd, hfirst] at hn
      obtain ⟨j, hj⟩ := hpowers (6*i+3) n
      rw [hn] at hj
      cases j with
      | zero => simp at hj; omega
      | succ j => rw [pow_succ] at hj; omega
  have hunique (x i j : ℕ) (hi : R x (g i)) (hj : R x (g j)) : i = j := by
    rcases horder _ _ _ hi hj with h | h
    · exact ginj (hgate i (g j) (gprop j).2.1 (gprop j).2.2 h).symm
    · exact ginj (hgate j (g i) (gprop i).2.1 (gprop i).2.2 h)
  have hex : ∃ i : Fin (k+1), ∀ s ∈ S, ¬ R s (g i) := by
    by_contra! hb
    choose a haS haR using hb
    let e : Fin (k+1) → S := fun i => ⟨a i, haS i⟩
    have he : Function.Injective e := by
      intro i j h
      apply Fin.ext
      have hval : a i = a j := congrArg Subtype.val h
      exact hunique (a i) i j (haR i) (by simpa only [hval] using haR j)
    have hc := Fintype.card_le_of_injective e he
    simp at hc
    omega
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, by omega, ?_⟩
  intro x hx
  refine ⟨htrans _ _ _ hx (hhit i), ?_⟩
  intro s hs hxs
  rcases horder _ _ _ hx hxs with h | h
  · have hEq : s = g i := hgate i s (hodd s hs).1 (hodd s hs).2 h
    exact hi s hs ⟨0, hEq⟩
  · exact hi s hs h

theorem Conjectures.Collatz.BasinGateGap : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let R : ℕ → ℕ → Prop := fun x t => ∃ k : ℕ, Tn k x = t; let cnt : ℕ → (ℕ → Prop) → ℕ := fun n p => (@Finset.filter ℕ p (fun i => Classical.propDecidable (p i)) (Finset.range n)).card; let F : ℕ → ℕ → ℝ := fun t X => (cnt X (fun i => R (i + 1) t) : ℝ); let L : ℕ → ℕ := fun X => Nat.ceil (Real.exp (Real.rpow (Real.log X) (1 / 9))); let K : ℕ → ℕ := fun X => Nat.floor ((2 * (X : ℝ)) / Real.rpow (Real.log X) (1 / 10)) / L X; let hi : ℕ → ℕ → ℕ → ℕ → ℕ := fun t X l k => cnt k (fun j => ∃ i : ℕ, i < l ∧ R (X + 1 + j * l + i) t); let lo : ℕ → ℕ → ℕ → ℕ → ℕ := fun t X l k => cnt k (fun j => ∀ i : ℕ, i < l → R (X + 1 + j * l + i) t); (∀ t : ℕ, 0 < t → t % 2 = 1 → t % 3 ≠ 0 → ∃ c : ℝ, 0 < c ∧ ∃ A : ℕ, ∀ X : ℕ, A ≤ X → c * X ≤ F t X) → (∀ t : ℕ, 0 < t → ∀ ε : ℝ, 0 < ε → ∃ A : ℕ, ∀ X : ℕ, A ≤ X → 0 < X ∧ 0 < L X ∧ 0 < K X ∧ F t (2 * X) / (2 * (X : ℝ)) - ε ≤ (lo t X (L X) (K X) : ℝ) / K X ∧ (hi t X (L X) (K X) : ℝ) / K X ≤ F t (2 * X) / (2 * (X : ℝ)) + ε) → ∀ k : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∃ A : ℕ, ∀ X : ℕ, A ≤ X → 0 < K X ∧ (∀ S : Finset ℕ, S.card ≤ k → (∀ s ∈ S, 1 < s ∧ s % 2 = 1) → δ * (K X : ℝ) ≤ (cnt (K X) (fun j => ∀ i : ℕ, i < L X → R (X + 1 + j * L X + i) 1 ∧ ∀ s ∈ S, ¬ R (X + 1 + j * L X + i) s) : ℝ)))) := by
  classical
  intro T f R cnt F L K hi lo hdens hcomp k
  let g : ℕ → ℕ := fun i => (4^(3*i+2)-1)/3
  have gp (i : ℕ) : 3*g i+1 = 4^(3*i+2) ∧ 1 < g i ∧ g i % 2 = 1 ∧ g i % 3 = 2 := by
    induction i with
    | zero => decide
    | succ i ih =>
      have hp : 4^(3*(i+1)+2) = 4^(3*i+2)*64 := by
        rw [show 3*(i+1)+2 = 3*i+2+3 by omega, pow_add]
        norm_num
      have he : g (i+1) = (4^(3*(i+1)+2)-1)/3 := rfl
      omega
  have hgen (i : ℕ) : ∃ c : ℝ, 0 < c ∧ ∃ A : ℕ, ∀ X ≥ A, c * (X : ℝ) ≤ F (g i) X :=
    hdens (g i) (by have h := (gp i).2.1; omega) (gp i).2.2.1 (by have h := (gp i).2.2.2; omega)
  have huni (n : ℕ) : ∃ c : ℝ, 0 < c ∧ ∃ A : ℕ,
      ∀ i ≤ n, ∀ X ≥ A, c * (X : ℝ) ≤ F (g i) X := by
    induction n with
    | zero =>
      obtain ⟨c, hc, A, hA⟩ := hgen 0
      refine ⟨c, hc, A, ?_⟩
      intro i hi X hX
      have e : i = 0 := by omega
      simpa only [e] using hA X hX
    | succ n ih =>
      obtain ⟨c, hc, A, hA⟩ := ih
      obtain ⟨d, hd, B, hB⟩ := hgen (n+1)
      refine ⟨min c d, lt_min hc hd, max A B, ?_⟩
      intro i hi X hX
      by_cases h : i ≤ n
      · exact (mul_le_mul_of_nonneg_right (min_le_left c d) (by positivity)).trans
          (hA i h X (le_trans (le_max_left _ _) hX))
      · have e : i = n+1 := by omega
        rw [e]
        exact (mul_le_mul_of_nonneg_right (min_le_right c d) (by positivity)).trans
          (hB X (le_trans (le_max_right _ _) hX))
  obtain ⟨c, hc, A, hA⟩ := huni k
  let δ := c/2
  have hd : 0 < δ := by dsimp [δ]; linarith
  have hlocal (i : ℕ) : ∃ B : ℕ, ∀ X ≥ B, 0 < X ∧ 0 < K X ∧
      F (g i) (2*X) / (2*(X : ℝ)) - δ ≤ (lo (g i) X (L X) (K X) : ℝ) / (K X : ℝ) := by
    obtain ⟨B, hB⟩ := hcomp (g i) (by have h := (gp i).2.1; omega) δ hd
    exact ⟨B, fun X hX => ⟨(hB X hX).1, (hB X hX).2.2.1, (hB X hX).2.2.2.1⟩⟩
  have huni2 (n : ℕ) : ∃ B : ℕ, ∀ i ≤ n, ∀ X ≥ B, 0 < X ∧ 0 < K X ∧
      F (g i) (2*X) / (2*(X : ℝ)) - δ ≤ (lo (g i) X (L X) (K X) : ℝ) / (K X : ℝ) := by
    induction n with
    | zero =>
      obtain ⟨B, hB⟩ := hlocal 0
      refine ⟨B, ?_⟩
      intro i hi X hX
      have e : i = 0 := by omega
      simpa only [e] using hB X hX
    | succ n ih =>
      obtain ⟨B, hB⟩ := ih
      obtain ⟨C, hC⟩ := hlocal (n+1)
      refine ⟨max B C, ?_⟩
      intro i hi X hX
      by_cases h : i ≤ n
      · exact hB i h X (le_trans (le_max_left _ _) hX)
      · have e : i = n+1 := by omega
        simpa only [e] using hC X (le_trans (le_max_right _ _) hX)
  obtain ⟨B, hB⟩ := huni2 k
  have hgateChoice (S : Finset ℕ) (hS : S.card ≤ k) (hodd : ∀ s ∈ S, 1 < s ∧ s % 2 = 1) :
      ∃ i ≤ k, ∀ x : ℕ, R x (g i) → R x 1 ∧ ∀ s ∈ S, ¬ R x s :=
    gateChoiceAux k S hS hodd
  refine ⟨δ, hd, max A B, ?_⟩
  intro X hX
  have hAX : A ≤ X := le_trans (le_max_left _ _) hX
  have hBX : B ≤ X := le_trans (le_max_right _ _) hX
  have hk : 0 < K X := (hB 0 (Nat.zero_le k) X hBX).2.1
  refine ⟨hk, ?_⟩
  intro S hS hodd
  obtain ⟨i, hik, hgate⟩ := hgateChoice S hS hodd
  obtain ⟨hxp, hkp, hlow⟩ := hB i hik X hBX
  have hxreal : (0 : ℝ) < X := by exact_mod_cast hxp
  have hkreal : (0 : ℝ) < (K X : ℝ) := by exact_mod_cast hkp
  have hden := hA i hik (2*X) (by omega)
  have hfrac : c ≤ F (g i) (2*X) / (2*(X : ℝ)) := by
    apply (le_div_iff₀ (by positivity : 0 < 2*(X : ℝ))).2
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hden
  have hδlo : δ ≤ (lo (g i) X (L X) (K X) : ℝ) / (K X : ℝ) := by
    dsimp [δ] at hlow ⊢
    linarith
  have hmul := (le_div_iff₀ hkreal).1 hδlo
  let p (j : ℕ) := ∀ a : ℕ, a < L X → R (X+1+j*L X+a) (g i)
  let q (j : ℕ) := ∀ a : ℕ, a < L X → R (X+1+j*L X+a) 1 ∧
    ∀ s ∈ S, ¬ R (X+1+j*L X+a) s
  let U := @Finset.filter ℕ p (fun j => Classical.propDecidable (p j)) (Finset.range (K X))
  let V := @Finset.filter ℕ q (fun j => Classical.propDecidable (q j)) (Finset.range (K X))
  have hsub : U ⊆ V := by
    intro j hj
    obtain ⟨hjr, hjp⟩ := (@Finset.mem_filter ℕ p (fun j => Classical.propDecidable (p j)) _ j).mp hj
    exact (@Finset.mem_filter ℕ q (fun j => Classical.propDecidable (q j)) _ j).mpr
      ⟨hjr, fun a ha => hgate _ (hjp a ha)⟩
  have hcard : (lo (g i) X (L X) (K X) : ℝ) ≤ (cnt (K X) q : ℝ) := by
    change (U.card : ℝ) ≤ (V.card : ℝ)
    exact_mod_cast Finset.card_le_card hsub
  exact hmul.trans hcard
