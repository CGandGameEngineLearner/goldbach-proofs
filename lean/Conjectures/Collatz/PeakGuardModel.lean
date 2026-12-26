import Mathlib

namespace LingzeGuard

def T (x : ℕ) := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
def X (i x : ℕ) := Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) i
def W (t x : ℕ) := ((Finset.range t).filter (fun i => X i x % 2 = 1)).card
def G (t x : ℕ) := 0 < t ∧ 1 < x ∧ 1 < X t x ∧ x ≠ X t x ∧
  x % 2 = 1 ∧ X t x % 2 = 1 ∧ x % 3 ≠ 0 ∧ X t x % 3 ≠ 0 ∧
  2 * max x (X t x) ≤ 3 * min x (X t x) + 1 ∧
  (∀ i : ℕ, 0 < i → i < t → max x (X t x) < X i x)
def R (m a b : ℕ) := 0 < b ∧ 3 ^ b < 2 ^ a ∧ 2 ^ a * m ^ b ≤ (3 * m + 1) ^ b

lemma scale (d : ℕ) (hd : 0 < d) : ∃ q : ℕ, 0 < q ∧
    2 * 3^d < 3 * (2^d * 2^q) ∧ 2 * (2^d * 2^q) < 3 * 3^d := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases h : d=0
    · subst d
      exact ⟨1,by decide,by decide,by decide⟩
    obtain ⟨q,hq,hu,hl⟩ := ih (by omega)
    by_cases cmp : 3^d < 2^d * 2^q
    · refine ⟨q,hq,?_⟩
      rw [pow_succ,pow_succ]
      constructor <;> linarith
    · refine ⟨q+1,by omega,?_⟩
      rw [pow_succ,pow_succ,pow_succ]
      constructor <;> linarith

lemma liftBound (m b : ℕ) (hm : 0 < m) :
    m * (3*m+1)^b ≤ (m*3^b+5^b)*m^b := by
  induction b with
  | zero => simp
  | succ b ih =>
    have h : (m*3^b+5^b)*(3*m+1) ≤ (m*(3^b*3)+5^b*5)*m := by
      have aux : (3:ℕ)^b ≤ 5^b := Nat.pow_le_pow_left (by decide) b
      nlinarith only [Nat.mul_le_mul_left m aux, Nat.le_mul_of_pos_left (5^b) hm]
    simp only [pow_succ]
    calc
      _ = m * (3*m+1)^b * (3*m+1) := by ring
      _ ≤ (m*3^b+5^b)*m^b*(3*m+1) := Nat.mul_le_mul_right _ ih
      _ = (m*3^b+5^b)*(3*m+1)*m^b := by ring
      _ ≤ (m*(3^b*3)+5^b*5)*m*m^b := Nat.mul_le_mul_right _ h
      _ = _ := by ring

lemma noR (m d : ℕ) (hm : 5^(2*d) < m) (a b : ℕ) (hb : b ≤ 2*d) : ¬ R m a b := by
  rintro ⟨_,lt,le⟩
  have pos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) hm
  have aux := Nat.le_of_mul_le_mul_right
    (show m*2^a*m^b ≤ (m*3^b+5^b)*m^b from by
      rw [mul_assoc]
      exact (Nat.mul_le_mul_left _ le).trans (liftBound m b pos)) (by positivity)
  have small := (Nat.pow_le_pow_right (show 0 < (5:ℕ) by decide) hb).trans_lt hm
  nlinarith only [aux,small,Nat.mul_le_mul_left m (show 3^b+1 ≤ 2^a from lt)]

lemma parameters (d q B : ℕ) :
    ∃ u y : ℕ, B < u ∧ 3 ∣ u ∧ y % 2 = 1 ∧ 3^d*u = 2^q*y+1 := by
  obtain ⟨k,hk,he⟩ := Nat.chineseRemainder
    (Nat.Coprime.pow (d+1) (q+1) (show (3:ℕ).Coprime 2 by decide)) 0 (2^q+1)
  obtain ⟨j,rfl⟩ := Nat.modEq_zero_iff_dvd.mp hk
  let e := 2^(q+1) * (B+2^q+1)
  let u := 3 * (j+e)
  have big : B+2^q+1 ≤ e := Nat.le_mul_of_pos_left _ (by positivity)
  have bound : B+2^q+1 ≤ u := by unfold u; omega
  have lift : 3^d * u ≡ 2^q+1 [MOD 2^(q+1)] := by
    have ez : e ≡ 0 [MOD 2^(q+1)] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    have h := (ez.add_left j).mul_left (3^(d+1))
    rw [add_zero] at h
    rw [show 3^d*u = 3^(d+1)*(j+e) by unfold u;rw [pow_succ,mul_assoc]]
    exact h.trans he
  have ge : 2^q+1 ≤ 3^d*u := by
    have := Nat.le_mul_of_pos_left u (show 0 < 3^d by positivity)
    omega
  obtain ⟨v,hv⟩ := (Nat.modEq_iff_dvd' ge).mp lift.symm
  have eq : 3^d*u = 2^q+1+2^(q+1)*v := by omega
  refine ⟨u,1+2*v,by have := Nat.zero_le (2^q);omega,dvd_mul_right _ _,by omega,?_⟩
  rw [eq,pow_succ]
  ring

lemma close (a b c x y u B : ℕ) (pa : 0 < a) (pb : 0 < b) (pc : 1 < c)
    (hu : c*(B+5) < u) (hx : b*u = x+1) (hy : a*u = c*y+1)
    (h₁ : 2*a < 3*(b*c)) (h₂ : 2*(b*c) < 3*a) :
    B < min x y ∧ x ≠ y ∧ 2*max x y < 3*min x y := by
  have big : 3*c < u := by nlinarith only [hu,pc,Nat.zero_le (c*B)]
  have bx : B < x := by
    have h : B+5 ≤ c*(B+5) := Nat.le_mul_of_pos_left _ (by omega)
    have := Nat.le_mul_of_pos_left u pb
    omega
  have by' : B < y := by
    by_contra! h
    nlinarith only [Nat.mul_le_mul_left c h,hu,pc,hy,Nat.le_mul_of_pos_left u pa]
  have e := congrArg (fun z => c*z) hx
  change c*(b*u) = c*(x+1) at e
  have ne : x ≠ y := by
    rintro rfl
    rcases lt_or_ge a (b*c) with lt|ge
    · nlinarith only [Nat.mul_le_mul_right u (Nat.succ_le_of_lt lt),e,hy,big,pc]
    · nlinarith only [Nat.mul_le_mul_right u ge,e,hy,pc]
  have hxy : 2*y < 3*x := by
    by_contra! h
    nlinarith only [Nat.mul_le_mul_right u (Nat.succ_le_of_lt h₁),e,hy,big,Nat.mul_le_mul_left c h]
  have hyx : 2*x < 3*y := by
    by_contra! h
    nlinarith only [Nat.mul_le_mul_right u (Nat.succ_le_of_lt h₂),e,hy,big,pc,Nat.mul_le_mul_left c h]
  exact ⟨by omega,ne,by omega⟩

lemma step (i x : ℕ) : X (i+1) x = T (X i x) := rfl

lemma rise (d u x : ℕ) (h : 2^d*u = x+1) (i : ℕ) (hi : i ≤ d) :
    X i x + 1 = 2^(d-i)*(3^i*u) := by
  induction i with
  | zero => simpa [show X 0 x = x by rfl] using h.symm
  | succ i ih =>
    have e := ih (by omega)
    rw [show d-i = d-(i+1)+1 by omega,pow_succ,mul_comm _ 2,mul_assoc] at e
    rw [step,T,ite_eq_right (by omega),pow_succ]
    rw [show 2^(d-(i+1))*(3^i*3*u) = 3*(2^(d-(i+1))*(3^i*u)) by ring]
    omega

lemma oddRun (d u x : ℕ) (h : 2^d*u = x+1) (i : ℕ) (hi : i < d) :
    X i x % 2 = 1 := by
  have e := rise _ _ _ h i hi.le
  rw [show d-i = d-i-1+1 by omega,pow_succ,mul_comm _ 2,mul_assoc] at e
  omega

lemma top (d u x y : ℕ) (h : 2^d*u = x+1) (near : 2*max x y < 3*min x y)
    (i : ℕ) (lo : 0 < i) (hi : i ≤ d) : max x y < X i x := by
  induction i with
  | zero => omega
  | succ j ih =>
    have odd := oddRun _ _ _ h j (by omega)
    have bound : x ≤ X j x := by
      by_cases hz : j=0
      · subst j; exact le_rfl
      · exact (le_max_left _ _).trans (ih (by omega) (by omega)).le
    rw [step,T,ite_eq_right (by omega)]
    omega

lemma fall (d q x y : ℕ) (h : X d x = 2^q*y) (i : ℕ) (hi : i ≤ q) :
    X (d+i) x = 2^(q-i)*y := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    have e := ih (by omega)
    rw [show q-i = q-(i+1)+1 by omega,pow_succ,mul_comm _ 2,mul_assoc] at e
    rw [← add_assoc,step,T,ite_eq_left (by omega)]
    omega

lemma tailHigh (d q x y : ℕ) (h : X d x = 2^q*y) (near : 2*max x y < 3*min x y)
    (i : ℕ) (lo : d ≤ i) (hi : i < d+q) : X i x % 2 = 0 ∧ max x y < X i x := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le lo
  have e := fall _ _ _ _ h j (by omega)
  rw [show q-j = q-j-1+1 by omega,pow_succ,mul_comm _ 2,mul_assoc] at e
  have lb : y ≤ 2^(q-j-1)*y := Nat.le_mul_of_pos_left _ (by positivity)
  omega

lemma notThree {z w v : ℕ} (h : 3 ∣ v) (e : v = w*z+1) : z % 3 ≠ 0 := by
  intro contra
  have m := dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero contra) w
  omega

theorem solve (d B : ℕ) (hd : 0 < d) :
    ∃ x t : ℕ, G t x ∧ B < min x (X t x) ∧ d < t ∧ W t x = d ∧
    (∀ i : ℕ, i < d → X i x % 2 = 1) ∧
    (∀ i : ℕ, d ≤ i → i < t → X i x % 2 = 0) ∧
    (∀ a b : ℕ, b ≤ 2 * d → ¬ R (min x (X t x)) a b) := by
  obtain ⟨q,hq,h₁,h₂⟩ := scale d hd
  let A := max (max B 1) (5^(2*d))
  obtain ⟨u,y,hu,dv,oy,hy⟩ := parameters d q (2^q*(A+5))
  have pu : 0 < u := (Nat.zero_le _).trans_lt hu
  obtain ⟨x,hx⟩ : ∃ x : ℕ, 2^d*u=x+1 :=
    ⟨2^d*u-1,Nat.sub_add_cancel (by positivity : 0 < 2^d*u) |>.symm⟩
  have pc : 1 < (2:ℕ)^q := Nat.one_lt_pow hq.ne' (by decide)
  obtain ⟨big,ne,near⟩ := close (3^d) (2^d) (2^q) x y u A (by positivity) (by positivity) pc hu hx hy h₁ h₂
  have nd : 3 ∣ x+1 := by rw [← hx]; exact dvd_mul_of_dvd_right dv _
  have nx : x % 3 ≠ 0 := by omega
  have ny : y % 3 ≠ 0 := notThree (dvd_mul_of_dvd_right dv _) hy
  have peak : X d x = 2^q*y := by
    have h := rise _ _ _ hx d le_rfl
    simpa [hy] using h
  have last : X (d+q) x = y := by simpa using fall _ _ _ _ peak q le_rfl
  have tail := tailHigh _ _ _ _ peak near
  have odd := oddRun _ _ _ hx
  have one : 1 < min x y := (le_trans (le_max_right B 1) (le_max_left _ _)).trans_lt big
  have large : B < min x y := (le_trans (le_max_left B 1) (le_max_left _ _)).trans_lt big
  have power : 5^(2*d) < min x y := (le_max_right _ _).trans_lt big
  refine ⟨x,d+q,?_,by rwa [last],by omega,?_,odd,fun i lo hi => (tail i lo hi).1,?_⟩
  · unfold G
    rw [last]
    refine ⟨by omega,by omega,by omega,ne,odd 0 hd,oy,nx,ny,by omega,?_⟩
    intro i lo hi
    by_cases h : d ≤ i
    · exact (tail i h hi).2
    · exact top _ _ _ _ hx near i lo (by omega)
  · have eq : ((Finset.range (d+q)).filter (fun i => X i x % 2 = 1)) = Finset.range d := by
      ext i
      rw [Finset.mem_filter,Finset.mem_range,Finset.mem_range]
      constructor
      · rintro ⟨hi,h⟩
        by_contra! h'
        have := (tail i h' hi).1
        omega
      · intro h
        exact ⟨by omega,odd i h⟩
    rw [W,eq,Finset.card_range]
  · rw [last]
    exact noR _ d power

end LingzeGuard

theorem Conjectures.Collatz.PeakGuardModel : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let X : ℕ → ℕ → ℕ := fun i x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) i; let W : ℕ → ℕ → ℕ := fun t x => ((Finset.range t).filter (fun i => X i x % 2 = 1)).card; let G : ℕ → ℕ → Prop := fun t x => 0 < t ∧ 1 < x ∧ 1 < X t x ∧ x ≠ X t x ∧ x % 2 = 1 ∧ X t x % 2 = 1 ∧ x % 3 ≠ 0 ∧ X t x % 3 ≠ 0 ∧ 2 * max x (X t x) ≤ 3 * min x (X t x) + 1 ∧ (∀ i : ℕ, 0 < i → i < t → max x (X t x) < X i x); let R : ℕ → ℕ → ℕ → Prop := fun m a b => 0 < b ∧ 3 ^ b < 2 ^ a ∧ 2 ^ a * m ^ b ≤ (3 * m + 1) ^ b; ∀ d B : ℕ, 0 < d → ∃ x t : ℕ, G t x ∧ B < min x (X t x) ∧ d < t ∧ W t x = d ∧ (∀ i : ℕ, i < d → X i x % 2 = 1) ∧ (∀ i : ℕ, d ≤ i → i < t → X i x % 2 = 0) ∧ (∀ a b : ℕ, b ≤ 2 * d → ¬ R (min x (X t x)) a b))) := by
  intro T' X' W' G' R' d B hd
  exact LingzeGuard.solve d B hd
