import Mathlib


theorem Conjectures.Collatz.ValleyRelative : by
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
    
    ∀ j b B H n : ℕ, j < b → (b = m ∨ b + 1 = m) →
    0 < B → H ≤ k j → n ≤ N k e j →
    (∀ i : ℕ, j < i → (i < b ∨ i = j + 1) → B ≤ x i) →
    let Y := W m b j x k e * (2 : ℝ) ^ (N k e j)
    ∃ J : ℕ, 0 < J ∧ (B : ℝ) * |Y - 2 ^ (n+H) * J| < m * Y) := by
  classical
  intro path₀ K₀ N₀ G₀ W₀ m x k e hm path j b B H n hj hb hB hH hn floor
  rcases path with ⟨hodd,hstep⟩
  let K (i : ℕ) : ℕ := ∑ z ∈ Finset.range i, k z
  let N (i : ℕ) : ℕ := ∑ z ∈ Finset.range i, (k z + e z)
  let a (i : ℕ) : ℝ := 2 ^ N i / 3 ^ K i
  let P (i : ℕ) : ℝ := a i * (x i : ℝ)
  let u (i : ℕ) : ℝ := (2:ℝ)^k i / 3^k i
  let δ : ℝ := if b = m then 0 else ((3:ℝ)^k b - 2^k b)/2^(k b+e b)
  let Y : ℝ := ((2:ℝ)^(N m) * (x m:ℝ)/(3^(K m)*(x 0:ℝ)) *
    (x 0:ℝ) * (1-δ/(x m:ℝ)) * 3^(K j) / 2^(N j)) * 2^(N j)
  change n  ≤  N j at hn
  change ∃ J : ℕ, 0 < J ∧ (B:ℝ)*|Y-2^(n+H)*J| < m*Y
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
  have Breal : (0:ℝ) < B := by exact_mod_cast hB
  have hupper (l : ℕ) (lo : j+1 ≤ l) (hi : l ≤ b) :
      (B:ℝ)*(P l-P (j+1))  ≤  ((l:ℝ)-((j:ℝ)+1))*P b := by
    induction l with
    | zero => omega
    | succ l ih =>
      by_cases eq : l=j
      · subst l; simp
      · have llo : j+1  ≤  l := by omega
        have bound : (B:ℝ) ≤ (x l:ℝ) := by exact_mod_cast floor l (by omega) (Or.inl (by omega))
        have hinc : (B:ℝ)*(P (l+1)-P l)  ≤  P b := by
          calc
            _  ≤  (B:ℝ)*a l := by
              apply mul_le_mul_of_nonneg_left _ Breal.le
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
  have hxj1 := hxr (j+1) (by omega)
  have base : (1:ℝ) < 2^e j := one_lt_pow₀ (by norm_num) (by have := (hstep j hjm).2.1; omega)
  have hBnext : (B:ℝ) ≤ x (j+1) := by exact_mod_cast floor (j+1) (by omega) (Or.inr rfl)
  have hBnext' : (B:ℝ) < (2:ℝ)^e j*x (j+1) := by
    exact hBnext.trans_lt (by simpa using mul_lt_mul_of_pos_right base hxj1)
  have hPnext : P (j+1) = ((2:ℝ)^e j*(x (j+1):ℝ))*(a j*u j) := by
    dsimp only [P,u]; rw [hac,pow_add]; ring
  have hBdiff : (B:ℝ)*(a j*u j) < P (j+1) := by
    rw [hPnext]; exact mul_lt_mul_of_pos_right hBnext' (mul_pos (apos j) (upos j))
  have mb : P b  ≤  (m:ℝ)*P b := by
    have h : (1:ℝ) ≤ m := by exact_mod_cast hm
    simpa using mul_le_mul_of_nonneg_right h (ppos b hbm).le
  have lower : (B:ℝ)*(Q-P b) < (m:ℝ)*P b := by
    have h : Q-P b ≤ a j*u j := by linarith
    exact ((mul_le_mul_of_nonneg_left h Breal.le).trans_lt hBdiff).trans_le (hnextb.trans mb)
  have upper : (B:ℝ)*(P b-Q) < (m:ℝ)*P b := by
    have h : P b-Q ≤ P b-P (j+1) := by linarith [mul_pos (apos j) (upos j)]
    have blt : (b:ℝ)-((j:ℝ)+1) < (m:ℝ) := by
      have br : (b:ℝ) ≤ m := by exact_mod_cast hbm
      linarith [Nat.cast_nonneg (α := ℝ) j]
    exact (((mul_le_mul_of_nonneg_left h Breal.le).trans (hupper b (by omega) le_rfl))).trans_lt
      (mul_lt_mul_of_pos_right blt (ppos b hbm))
  have ab : (B:ℝ)*|P b-Q|<(m:ℝ)*P b := by
    calc
      _ = |(B:ℝ)*(P b-Q)| := by rw [abs_mul,abs_of_pos Breal]
      _ < _ := abs_lt.mpr ⟨by nlinarith only [lower],upper⟩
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
  have hY : Y = 3^(K j)*P b := by
    rw [←he]; dsimp only [Y,a]
    have h0 := (hxr 0 (Nat.zero_le m)).ne'
    have hm' := (hxr m le_rfl).ne'
    field_simp
  have cop : Nat.Coprime (2^k j) (3^k j) :=
    ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
  have d : 2^k j ∣ x j+1 := by
    apply cop.dvd_of_dvd_mul_left
    rw [←(hstep j hjm).2.2]
    exact dvd_mul_right .. 
  obtain ⟨q,hq⟩ := (pow_dvd_pow 2 hH).trans d
  have qp : 0 < q := by
    by_contra! h
    have eq : q=0 := by omega
    simp [eq] at hq
  refine ⟨2^(N j-n)*q, Nat.mul_pos (by positivity) qp, ?_⟩
  have hqc : (x j:ℝ)+1=(2:ℝ)^H*q := by exact_mod_cast hq
  have hp : (2:ℝ)^n * 2^(N j-n) = 2^(N j) := by
    rw [←pow_add]; congr 1; omega
  have hr : (2:ℝ)^(n+H)*((2^(N j-n)*q:ℕ):ℝ)=3^(K j)*Q := by
    push_cast
    dsimp only [Q,a]; rw [hqc,pow_add]
    calc
      _ = ((2:ℝ)^n*2^(N j-n))*(2^H*q) := by ring
      _ = _ := by rw [hp]; field_simp
  rw [hY,hr,←mul_sub,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 3^(K j))]
  nlinarith only [mul_lt_mul_of_pos_left ab (by positivity : (0:ℝ) < 3^(K j))]
