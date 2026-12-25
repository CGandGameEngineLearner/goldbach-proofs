import Mathlib


theorem Conjectures.Collatz.ValleyAbsolute : by
  classical
  exact (
    let path : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ) → Prop := fun m x k e =>
      (∀ i : ℕ, i ≤ m → x i % 2 = 1) ∧
      (∀ i : ℕ, i < m → 0 < k i ∧ 0 < e i ∧
        2 ^ k i * (2 ^ e i * x (i + 1) + 1) = 3 ^ k i * (x i + 1))
    let K : (ℕ → ℕ) → ℕ → ℕ := fun k j => ∑ i ∈ Finset.range j, k i
    let N : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℕ := fun k e j =>
      ∑ i ∈ Finset.range j, (k i + e i)
    let G : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ) → ℝ := fun m x k e =>
      (2 : ℝ) ^ (N k e m) * (x m : ℝ) / (3 ^ (K k m) * (x 0 : ℝ))
    let W : ℕ → ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ) → ℝ :=
      fun m b j x k e =>
        let δ : ℝ := if b = m then 0 else
          ((3 : ℝ) ^ k b - 2 ^ k b) / 2 ^ (k b + e b)
        G m x k e * x 0 * (1 - δ / (x m : ℝ)) * 3 ^ (K k j) / 2 ^ (N k e j)
    ∀ (m : ℕ) (x k e : ℕ → ℕ), 0 < m → path m x k e →
    
    ∀ j b X R H F : ℕ, j < b → (b = m ∨ b + 1 = m) →
    0 < X → X ≤ x j → 0 < F → H ≤ k j →
    F * 2 ^ H < 3 ^ H → F * m * (X+1) + m < R * X →
    (∀ i : ℕ, j < i → i < b → R * x j < x i) →
    (F : ℝ) * |W m b j x k e - ((x j : ℝ) + 1)| < 1) := by
  classical
  intro path₀ K₀ N₀ G₀ W₀ m x k e hm path j b X R H F hj hb hX hXj hF hH hpow hbudget floor
  rcases path with ⟨hodd,hstep⟩
  let K (i : ℕ) : ℕ := ∑ z ∈ Finset.range i, k z
  let N (i : ℕ) : ℕ := ∑ z ∈ Finset.range i, (k z + e z)
  let a (i : ℕ) : ℝ := 2 ^ N i / 3 ^ K i
  let P (i : ℕ) : ℝ := a i * (x i : ℝ)
  let u (i : ℕ) : ℝ := (2:ℝ)^k i / 3^k i
  let δ : ℝ := if b = m then 0 else ((3:ℝ)^k b - 2^k b)/2^(k b+e b)
  let W : ℝ := ((2:ℝ)^(N m) * (x m:ℝ)/(3^(K m)*(x 0:ℝ)) *
    (x 0:ℝ) * (1-δ/(x m:ℝ)) * 3^(K j) / 2^(N j))
  change (F:ℝ)*|W-((x j:ℝ)+1)|<1
  have hbm : b  ≤  m := by rcases hb with h|h <;> omega
  have hjm : j < m := by omega
  have hx (i : ℕ) (hi : i  ≤  m) : 0 < x i := by have := hodd i hi; omega
  have hxr (i : ℕ) (hi : i  ≤  m) : (0:ℝ) < x i := by exact_mod_cast hx i hi
  have hK (i : ℕ) : K (i+1) = K i + k i := by simp [K,Finset.sum_range_succ]
  have hN (i : ℕ) : N (i+1) = N i + (k i+e i) := by simp [N,Finset.sum_range_succ]
  have hac (i : ℕ) : a (i+1) = a i * ((2:ℝ)^(k i+e i)/3^k i) := by
    dsimp only [a]; rw [hN,hK,pow_add (2:ℝ) (N i),pow_add (3:ℝ) (K i)]
    ring
  have apos (i : ℕ) : 0 < a i := by dsimp [a]; positivity
  have upos (i : ℕ) : 0 < u i := by dsimp [u]; positivity
  have ule (i : ℕ) : u i  ≤  1 := by
    apply (div_le_one (by positivity : (0:ℝ) < 3^k i)).2
    gcongr; norm_num
  have ppos (i : ℕ) (hi : i  ≤  m) : 0 < P i := mul_pos (apos i) (hxr i hi)
  have hs (i : ℕ) (hi : i < m) : P (i+1) = P i + a i*(1-u i) := by
    have edge : (2:ℝ)^k i*(2^e i*(x (i+1):ℝ)+1) = 3^k i*((x i:ℝ)+1) := by
      exact_mod_cast (hstep i hi).2.2
    have heqs : ((2:ℝ)^(k i+e i)/3^k i)*(x (i+1):ℝ) = (x i:ℝ)+(1-u i) := by
      dsimp only [u]; rw [pow_add]; field_simp; nlinarith only [edge]
    dsimp only [P]; rw [hac, mul_assoc, heqs]; ring
  have hmono1 (i : ℕ) (hi : i < m) : P i  ≤  P (i+1) := by
    rw [hs i hi]; linarith [mul_nonneg (apos i).le (sub_nonneg.mpr (ule i))]
  have hmono (i l : ℕ) (hil : i ≤ l) (hl : l ≤ m) : P i ≤ P l := by
    induction l with
    | zero =>
      have eq : i=0 := by omega
      subst i; rfl
    | succ l ih =>
      by_cases heq : i=l+1
      · simp [heq]
      · exact (ih (by omega) (by omega)).trans (hmono1 l (by omega))
  let B : ℝ := (R:ℝ)*(x j:ℝ)
  have Breal : 0 ≤ B := by dsimp only [B]; positivity
  have hupper (l : ℕ) (lo : j+1 ≤ l) (hi : l ≤ b) :
      B*(P l-P (j+1))  ≤  ((l:ℝ)-((j:ℝ)+1))*P b := by
    induction l with
    | zero => omega
    | succ l ih =>
      by_cases eq : l=j
      · subst l; simp
      · have llo : j+1  ≤  l := by omega
        have bound : B ≤ (x l:ℝ) := by
          dsimp only [B]; exact_mod_cast (floor l (by omega) (by omega)).le
        have hinc : B*(P (l+1)-P l)  ≤  P b := by
          calc
            _  ≤  B*a l := by
              apply mul_le_mul_of_nonneg_left _ Breal
              rw [hs l (by omega)]
              nlinarith only [mul_nonneg (apos l).le (upos l).le]
            _  ≤  (x l:ℝ)*a l := mul_le_mul_of_nonneg_right bound (apos l).le
            _ = P l := by dsimp only [P]; ring
            _  ≤  P b := hmono l b (by omega) hbm
        push_cast
        nlinarith only [ih llo (by omega),hinc]
  let Q : ℝ := a j*((x j:ℝ)+1)
  have hqnext : Q-P (j+1) = a j*u j := by rw [hs j hjm]; dsimp only [P,Q]; ring
  have hnextb : P (j+1) ≤ P b := hmono _ _ (by omega) hbm
  have Fr : (0:ℝ) < F := by exact_mod_cast hF
  have Xr : (0:ℝ) < X := by exact_mod_cast hX
  have mj : (0:ℝ) < m := by exact_mod_cast hm
  have hpowr : (F:ℝ)*2^H < (3:ℝ)^H := by exact_mod_cast hpow
  have hsmall : (F:ℝ)*((2:ℝ)/3)^H < 1 := by
    rw [div_pow,←mul_div_assoc]
    exact (div_lt_one (by positivity)).2 hpowr
  have ue : u j ≤ ((2:ℝ)/3)^H := by
    dsimp only [u]; rw [←div_pow]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hH
  have rsmall : (F:ℝ)*u j < 1 := (mul_le_mul_of_nonneg_left ue Fr.le).trans_lt hsmall
  have lower : (F:ℝ)*(Q-P b) < a j := by
    have hu : Q-P b  ≤  a j*u j := by linarith only [hnextb,hqnext]
    have uu := mul_le_mul_of_nonneg_left hu Fr.le
    have uv := mul_lt_mul_of_pos_left rsmall (apos j)
    nlinarith only [uu,uv]
  have xjpos := hxr j (by omega)
  have budget0 : (F:ℝ)*m*((X:ℝ)+1)+m < (R:ℝ)*X := by exact_mod_cast hbudget
  have xr : (X:ℝ) ≤ x j := by exact_mod_cast hXj
  have slope : (F:ℝ)*m < R := by
    by_contra! h
    have HH := mul_le_mul_of_nonneg_right h Xr.le
    nlinarith only [HH,budget0,mj,mul_pos Fr mj]
  have budget : (F:ℝ)*m*((x j:ℝ)+1)+m < B := by
    dsimp only [B]
    have HH := mul_nonneg (sub_nonneg.mpr slope.le) (sub_nonneg.mpr xr)
    nlinarith only [budget0,HH]
  have upper0 : B*(P b-Q) ≤ (m:ℝ)*P b := by
    have hh : P b-Q ≤ P b-P (j+1) := by linarith [mul_pos (apos j) (upos j)]
    have CC : (b:ℝ)-((j:ℝ)+1) ≤ m := by
      have br : (b:ℝ) ≤ m := by exact_mod_cast hbm
      linarith [Nat.cast_nonneg (α:=ℝ) j]
    exact ((mul_le_mul_of_nonneg_left hh Breal).trans (hupper b (by omega) le_rfl)).trans
      (mul_le_mul_of_nonneg_right CC (ppos b hbm).le)
  have upper : (F:ℝ)*(P b-Q) < a j := by
    by_contra! HH
    have bbpos : 0  ≤  B-(m:ℝ) := by
      have aux : 0  ≤  (F:ℝ)*m*((x j:ℝ)+1) := by positivity
      linarith only [aux,budget]
    have C1 := mul_le_mul_of_nonneg_right HH bbpos
    have C2 := mul_le_mul_of_nonneg_left upper0 Fr.le
    have C3 := mul_lt_mul_of_pos_left budget (apos j)
    dsimp only [Q] at C1 C2
    nlinarith only [C1,C2,C3]
  have he : a m*((x m:ℝ)-δ)=P b := by
    rcases hb with eq|eq
    · subst b; simp [δ,P]
    · have hbm' : b≠m := by omega
      have hed : a (b+1)*(((3:ℝ)^k b-2^k b)/2^(k b+e b))=a b*(1-u b) := by
        rw [hac]; dsimp only [u]; field_simp
      have hδ : δ=((3:ℝ)^k b-2^k b)/2^(k b+e b) := by simp [δ,hbm']
      rw [hδ,←eq]
      have hh := hs b (by omega)
      change a (b+1)*(x (b+1):ℝ) = P b + a b*(1-u b) at hh
      linarith only [hh,hed]
  have hW : W*a j=P b := by
    rw [←he]; dsimp only [W,a]
    have h0 := (hxr 0 (Nat.zero_le m)).ne'
    have hm' := (hxr m le_rfl).ne'
    field_simp
  have ab : (F:ℝ)*|P b-Q| < a j := by
    calc
      _ = |(F:ℝ)*(P b-Q)| := by rw [abs_mul,abs_of_pos Fr]
      _ < _ := abs_lt.mpr ⟨by nlinarith only [lower],upper⟩
  have rew : (W-((x j:ℝ)+1))*a j=P b-Q := by
    dsimp only [Q]
    nlinarith only [hW]
  have last : ((F:ℝ)*|W-((x j:ℝ)+1)|)*a j < 1*a j := by
    rw [mul_assoc,←abs_of_pos (apos j),←abs_mul,abs_of_pos (apos j),rew,one_mul]
    exact ab
  by_contra! bad
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_right bad (apos j).le)) last
