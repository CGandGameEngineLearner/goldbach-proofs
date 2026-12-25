import Mathlib



theorem Conjectures.Collatz.GridFreshRoot : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let R : ℕ → ℕ → Prop := fun x t => ∃ k : ℕ, Tn k x = t; let UnitOdd : ℕ → Prop := fun s => 0 < s ∧ s % 2 = 1 ∧ s % 3 ≠ 0; let Fresh : ℕ → Prop := fun s => ∀ j : ℕ, 0 < j → Tn j s ≠ s; ∀ t : ℕ, UnitOdd t → ∃ s e : ℕ, UnitOdd s ∧ 0 < e ∧ e ≤ 6 ∧ 3 * s + 1 = 2 ^ e * t ∧ Tn e s = t ∧ s ≤ 22 * t ∧ Fresh s)) := by
  intro T U R P F t ht
  obtain ⟨pt,ot,ut⟩ := ht
  have pair : ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ 6 ∧
      ((2^i*t) % 9 = 4 ∨ (2^i*t) % 9 = 7) ∧
      ((2^j*t) % 9 = 4 ∨ (2^j*t) % 9 = 7) := by
    have r : t % 9 = 1 ∨ t % 9 = 2 ∨ t % 9 = 4 ∨ t % 9 = 5 ∨ t % 9 = 7 ∨ t % 9 = 8 := by omega
    rcases r with h|h|h|h|h|h
    · exact ⟨2,4,by norm_num; omega⟩
    · exact ⟨1,3,by norm_num; omega⟩
    · exact ⟨2,6,by norm_num; omega⟩
    · exact ⟨3,5,by norm_num; omega⟩
    · exact ⟨4,6,by norm_num; omega⟩
    · exact ⟨1,5,by norm_num; omega⟩
  have add (a b x) : U (a+b) x = U b (U a x) := by
    induction b with
    | zero => rfl
    | succ b ih => exact congrArg T ih
  have evenStep (d t : ℕ) : U d (2^d*t) = t := by
    induction d with
    | zero => simp [U]
    | succ d ih =>
      rw [Nat.add_comm,add,pow_add,pow_one,mul_assoc]
      have aux (v : ℕ) : U 1 (2*v) = v := by change T (2*v) = v; simp [T]
      rw [aux, ih]
  have make (e : ℕ) (hp : 1 ≤ e) (he : e ≤ 6)
      (hm : (2^e*t) % 9 = 4 ∨ (2^e*t) % 9 = 7) :
      ∃ x, P x ∧ 3*x+1 = 2^e*t ∧ U e x = t ∧ x ≤ 22*t ∧
        ∀ m d : ℕ, 0 < m → m+d=e → U m x = 2^d*t := by
    have le := Nat.mul_le_mul_right t (Nat.pow_le_pow_right (by decide : 0 < 2) he)
    have ev := Nat.even_iff.mp ((Nat.even_pow.mpr (show Even 2 ∧ e ≠ 0 from ⟨by decide,by omega⟩)).mul_right t)
    let x := (2^e*t-1)/3
    have h : P x := by unfold P x; omega
    have eq : 3*x+1 = 2^e*t := by unfold x; omega
    have all (m d : ℕ) (p : 0 < m) (s : m+d = e) : U m x = 2^d*t := by
      obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le p
      have aux : U 1 x = 2^a*(2^d*t) := by
        change T x = _
        dsimp [T]
        rw [ite_eq_right (by have := h.2.1; omega),eq,← s,add_assoc,pow_add,pow_add 2 a d]
        rw [mul_assoc, mul_assoc]
        simp
      change U (1+a) x = _
      rw [add,aux,evenStep]
    exact ⟨x,h,eq,by simpa using all e 0 hp (by simp),by norm_num at le; omega,all⟩
  obtain ⟨i,j,hi,hij,hj,ri,rj⟩ := pair
  obtain ⟨x,hx,ex,ux,bx,_⟩ := make i hi (by omega) ri
  obtain ⟨y,hy,ey,uy,byy,tail⟩ := make j (by omega) hj rj
  by_cases fx : F x
  · exact ⟨x,i,hx,hi,by omega,ex,ux,bx,fx⟩
  refine ⟨y,j,hy,by omega,hj,ey,uy,byy,?_⟩
  intro b pb eb
  unfold F at fx
  push Not at fx
  obtain ⟨a,pa,ea⟩ := fx
  have repeatU (z p : ℕ) (h : U p z = z) (d : ℕ) : U (d*p) z = z := by
    induction d with
    | zero => simp [U]
    | succ d ih => rw [Nat.succ_mul,add,ih,h]
  let l := j*(a*b)
  have xl : U l x = x := by rw [show l = j*b*a by unfold l; ring]; exact repeatU _ _ ea _
  have yl : U l y = y := by rw [show l = j*a*b by unfold l; ring]; exact repeatU _ _ eb _
  have lb : j ≤ l := Nat.le_mul_of_pos_right _ (by positivity)
  have e : U (j-i) y = x := by
    rw [← yl,← add,show l+(j-i) = j+(l-i) by omega,add,uy,← ux,← add,show i+(l-i)=l by omega,xl]
  rw [tail (j-i) i (by omega) (by omega)] at e
  have ev := Nat.even_iff.mp ((Nat.even_pow.mpr (show Even 2 ∧ i ≠ 0 from ⟨by decide,by omega⟩)).mul_right t)
  have := hx.2.1
  omega
