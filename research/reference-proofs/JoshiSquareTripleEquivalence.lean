import Mathlib

/-!
# Parity restrictions in the square-triple reduction of ABC

The desk's two factored inequalities and its ABC endpoint occur below in their
frozen form. The unrestricted square-triple lift was established in project
PRs #4053 and #4058. This file treats each parity branch separately and gives
the explicit sum-and-difference equivalence on ordered pairs of coprime roots.
-/

namespace JoshiSquareAudit

/- Frozen propositions from the Joshi–ABC desk. -/

def Endpoint : Prop :=
  let rad := fun (n : ℕ) => n.primeFactors.prod id; let h := fun (a b : ℕ) => Real.log ((a:ℝ)+b); let r := fun (a b : ℕ) => Real.log (rad (a*b*(a+b))); ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ a b : ℕ, 0<a → 0<b → Nat.Coprime a b → h a b ≤ (1+ε)*r a b+C

def SquareBound : Prop :=
  have x1 : ℕ → ℕ := fun (x1 : ℕ) => x1.primeFactors.prod id; ∀ (x2 : ℝ), (0 : ℝ) < x2 → ∃ (x4 : ℝ), ∀ (x5 x6 : ℕ), (0 : ℕ) < x5 → x5 < x6 → x5.Coprime x6 → Real.log ↑(x6 ^ (2 : ℕ)) ≤ ((1 : ℝ) + x2) * Real.log ↑(x1 (x5 ^ (2 : ℕ) * (x6 ^ (2 : ℕ) - x5 ^ (2 : ℕ)) * x6 ^ (2 : ℕ))) + x4

def OddFactored : Prop :=
  ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ), ∀ (x4 x5 : ℕ), (0 : ℕ) < x4 → x4 < x5 → x4.Coprime x5 → Odd (x5 - x4) → Real.log ↑(x5 ^ (2 : ℕ)) ≤ ((1 : ℝ) + x1) * Real.log ↑(x4.primeFactors.prod id * x5.primeFactors.prod id * (x5 - x4).primeFactors.prod id * (x5 + x4).primeFactors.prod id) + x3

def EvenFactored : Prop :=
  ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ), ∀ (x4 x5 : ℕ), (0 : ℕ) < x4 → x4 < x5 → x4.Coprime x5 → Even (x5 - x4) → Real.log ↑(x5 ^ (2 : ℕ)) ≤ ((1 : ℝ) + x1) * Real.log ↑(x4.primeFactors.prod id * x5.primeFactors.prod id * ((x5 - x4) / (2 : ℕ)).primeFactors.prod id * ((x5 + x4) / (2 : ℕ)).primeFactors.prod id) + x3

private def rad (n : ℕ) : ℕ := n.primeFactors.prod id

private theorem rad_pos (n : ℕ) : 0 < rad n :=
  Finset.one_le_prod (fun _ h => (Nat.prime_of_mem_primeFactors h).one_le)

private theorem rad_mul_le (m n : ℕ) : rad (m * n) ≤ rad m * rad n := by
  calc
    rad (m * n) = 1 * rad (m * n) := (one_mul _).symm
    _ ≤ rad (m.gcd n) * rad (m * n) := Nat.mul_le_mul_right _ (rad_pos _)
    _ = _ := Nat.prod_primeFactors_gcd_mul_prod_primeFactors_mul m n id

private theorem square_radical_factor {u v s t : ℕ}
    (hu : 0 < u) (hv : 0 < v) (hs : 0 < s) (ht : 0 < t) (hsub : v ^ 2 - u ^ 2 = s * t) :
    rad (u ^ 2 * (v ^ 2 - u ^ 2) * v ^ 2) ≤ rad (u * s * v) * t := by
  have hpf : (u ^ 2 * (v ^ 2 - u ^ 2) * v ^ 2).primeFactors =
      ((u * s * v) * t).primeFactors := by
    rw [hsub]
    simp (disch := positivity) only [Nat.primeFactors_mul, Nat.primeFactors_pow]
    ext p
    simp only [Finset.mem_union]
    tauto
  calc
    _ = rad ((u * s * v) * t) := congrArg (fun d : Finset ℕ => d.prod id) hpf
    _ ≤ rad (u * s * v) * rad t := rad_mul_le _ _
    _ ≤ rad (u * s * v) * t := Nat.mul_le_mul_left _ (Nat.le_of_dvd ht (Nat.prod_primeFactors_dvd _))

/-- Passing from a+b=c to a²+(c²−a²)=c² adds only the factor a+c to the radical. -/
private theorem square_radical_le {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hsum : a + b = c) :
    rad (a ^ 2 * (c ^ 2 - a ^ 2) * c ^ 2) ≤ rad (a * b * c) * (2 * c) := by
  have hc : 0 < c := by omega
  have hfac : a ^ 2 + b * (a + c) = c ^ 2 := by rw [← hsum]; ring
  have hsub : c ^ 2 - a ^ 2 = b * (a + c) := by omega
  exact (square_radical_factor ha hc hb (by omega) hsub).trans (Nat.mul_le_mul_left _ (by omega))

theorem squareBound_of_endpoint (h : Endpoint) : SquareBound := by
  intro ε hε
  obtain ⟨K, hK⟩ := h ε hε
  refine ⟨K, ?_⟩
  intro u v hu huv hcop
  have hs : u ^ 2 < v ^ 2 := Nat.pow_lt_pow_left huv (by decide)
  have hc : (u ^ 2).Coprime (v ^ 2 - u ^ 2) :=
    (Nat.coprime_sub_self_right hs.le).mpr ((hcop.pow_left 2).pow_right 2)
  have hadd : u ^ 2 + (v ^ 2 - u ^ 2) = v ^ 2 := by omega
  have hg := hK (u ^ 2) (v ^ 2 - u ^ 2) (pow_pos hu 2) (Nat.sub_pos_of_lt hs) hc
  change Real.log (((u ^ 2 : ℕ) : ℝ) + ((v ^ 2 - u ^ 2 : ℕ) : ℝ)) ≤
    (1 + ε) * Real.log (rad (u ^ 2 * (v ^ 2 - u ^ 2) * (u ^ 2 + (v ^ 2 - u ^ 2))) : ℝ) + K at hg
  rw [← Nat.cast_add, hadd] at hg
  exact hg

/-- Square triples selected by a predicate on their roots. -/
def SquareBoundOn (P : ℕ → ℕ → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ u v : ℕ, 0 < u → u < v → u.Coprime v → P u v →
    Real.log ((v ^ 2 : ℕ) : ℝ) ≤ (1 + ε) *
      Real.log (((u ^ 2 * (v ^ 2 - u ^ 2) * v ^ 2).primeFactors.prod id : ℕ) : ℝ) + K

private def HasSquareLift (P : ℕ → ℕ → Prop) (a b : ℕ) : Prop :=
  ∃ u v : ℕ, 0 < u ∧ u < v ∧ u.Coprime v ∧ P u v ∧ a + b ≤ 2 * v ∧
    rad (u ^ 2 * (v ^ 2 - u ^ 2) * v ^ 2) ≤ rad (a * b * (a + b)) * (2 * (a + b))

private theorem sum_lift {P : ℕ → ℕ → Prop} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) (hp : P a (a + b)) : HasSquareLift P a b := by
  exact ⟨a, a + b, ha, by omega, Nat.coprime_self_add_right.mpr hab, hp, by omega,
    square_radical_le ha hb rfl⟩

private theorem swap_lift {P : ℕ → ℕ → Prop} {a b : ℕ}
    (h : HasSquareLift P b a) : HasSquareLift P a b := by
  simpa only [HasSquareLift, Nat.add_comm b a, Nat.mul_comm b a] using h

private theorem endpoint_of_lifts {P : ℕ → ℕ → Prop} (h : SquareBoundOn P)
    (pick : ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → HasSquareLift P a b) : Endpoint := by
  intro ε hε
  let δ := ε / (2 + ε)
  have hd : 0 < 2 + ε := by linarith
  have hδ : 0 < δ := div_pos hε hd
  have hδ1 : δ < 1 := (div_lt_one hd).mpr (by linarith)
  have he : (1 - δ) * (1 + ε) = 1 + δ := by
    dsimp [δ]
    field_simp [hd.ne']
    ring
  obtain ⟨K, hK⟩ := h δ hδ
  refine ⟨((3 + δ) * Real.log 2 + K) / (1 - δ), ?_⟩
  intro a b ha hb hab
  obtain ⟨u, v, hu, huv, huvC, hp, hcut, hrad⟩ := pick a b ha hb hab
  let c := a + b
  have hc : 0 < c := by dsimp [c]; omega
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hvR : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (lt_trans hu huv)
  have hlogc : Real.log (c : ℝ) ≤ Real.log 2 + Real.log (v : ℝ) := by
    calc
      _ ≤ Real.log (2 * (v : ℝ)) := Real.log_le_log hcR (by exact_mod_cast hcut)
      _ = _ := Real.log_mul (by norm_num) hvR.ne'
  have hradR : (0 : ℝ) < (rad (a * b * c) : ℝ) := by exact_mod_cast rad_pos _
  have hsqR : (0 : ℝ) < (rad (u ^ 2 * (v ^ 2 - u ^ 2) * v ^ 2) : ℝ) := by
    exact_mod_cast rad_pos _
  have hlog : Real.log (rad (u ^ 2 * (v ^ 2 - u ^ 2) * v ^ 2) : ℝ) ≤
      Real.log (rad (a * b * c) : ℝ) + (Real.log 2 + Real.log (c : ℝ)) := by
    calc
      _ ≤ Real.log ((rad (a * b * c) : ℝ) * (2 * (c : ℝ))) :=
        Real.log_le_log hsqR (by exact_mod_cast hrad)
      _ = _ := by
        rw [Real.log_mul hradR.ne' (by positivity), Real.log_mul (by norm_num) hcR.ne']
  have hbase := hK u v hu huv huvC hp
  change Real.log ((v ^ 2 : ℕ) : ℝ) ≤
    (1 + δ) * Real.log (rad (u ^ 2 * (v ^ 2 - u ^ 2) * v ^ 2) : ℝ) + K at hbase
  simp only [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at hbase
  have hscale := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 1 + δ by linarith)
  have hrew : ((1 + ε) * Real.log (rad (a * b * c) : ℝ)) * (1 - δ) =
      (1 + δ) * Real.log (rad (a * b * c) : ℝ) := by
    rw [← he]
    ring
  have hfin : Real.log (c : ℝ) - (1 + ε) * Real.log (rad (a * b * c) : ℝ) ≤
      ((3 + δ) * Real.log 2 + K) / (1 - δ) := by
    apply (le_div_iff₀ (sub_pos.mpr hδ1)).mpr
    nlinarith only [hbase, hscale, hrew, hlogc]
  have hcast : (c : ℝ) = (a : ℝ) + (b : ℝ) := by simp [c]
  change Real.log ((a : ℝ) + (b : ℝ)) ≤ (1 + ε) * Real.log (rad (a * b * c) : ℝ) + _
  rw [← hcast]
  linarith only [hfin]

private theorem endpoint_of_squareBoundOn {P : ℕ → ℕ → Prop} (h : SquareBoundOn P)
    (pick : ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → P a (a + b) ∨ P b (a + b)) :
    Endpoint := by
  apply endpoint_of_lifts h
  intro a b ha hb hab
  rcases pick a b ha hb hab with hp | hp
  · exact sum_lift ha hb hab hp
  · exact swap_lift (sum_lift hb ha hab.symm (by simpa only [Nat.add_comm b a] using hp))

theorem squareBoundOn_iff_endpoint (P : ℕ → ℕ → Prop)
    (pick : ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → P a (a + b) ∨ P b (a + b)) :
    SquareBoundOn P ↔ Endpoint := by
  refine ⟨fun h => endpoint_of_squareBoundOn h pick, ?_⟩
  intro h ε hε
  obtain ⟨K, hK⟩ := squareBound_of_endpoint h ε hε
  exact ⟨K, fun u v hu huv hcop _ => hK u v hu huv hcop⟩

theorem endpoint_of_squareBound (h : SquareBound) : Endpoint := by
  apply endpoint_of_squareBoundOn (P := fun _ _ => True)
  · intro ε hε
    obtain ⟨K, hK⟩ := h ε hε
    exact ⟨K, fun u v hu huv hcop _ => hK u v hu huv hcop⟩
  · exact fun _ _ _ _ _ => Or.inl trivial

theorem squareBound_iff_endpoint : SquareBound ↔ Endpoint :=
  ⟨endpoint_of_squareBound, squareBound_of_endpoint⟩

/-- Restricting to square triples with odd root difference suffices. -/
theorem oddDifferenceSquareBound_iff_endpoint :
    SquareBoundOn (fun u v => Odd (v - u)) ↔ Endpoint := by
  apply squareBoundOn_iff_endpoint
  intro a b _ _ hab
  by_cases hb : Odd b
  · exact Or.inl (by simpa using hb)
  · have hd : 2 ∣ b := by
      by_contra h
      exact hb (Nat.coprime_two_left.mp (Nat.prime_two.coprime_iff_not_dvd.mpr h))
    have ha : Odd a := Nat.coprime_two_right.mp (hab.coprime_dvd_right hd)
    exact Or.inr (by simpa using ha)

/-- Restricting to square triples with the smaller root at most half the larger root suffices. -/
theorem halfRootSquareBound_iff_endpoint :
    SquareBoundOn (fun u v => 2 * u ≤ v) ↔ Endpoint := by
  apply squareBoundOn_iff_endpoint
  intro a b _ _ _
  omega

private theorem odd_summands_lift {u v : ℕ} (hu : 0 < u) (huv : u < v)
    (hcop : u.Coprime v) (hoddU : Odd u) (hoddV : Odd v) :
    HasSquareLift (fun x y => Even (y - x)) u v := by
  have hd : 0 < v - u := Nat.sub_pos_of_lt huv
  have hfac : v ^ 2 - u ^ 2 = (u + v) * (v - u) := by
    zify [huv.le, show u ^ 2 ≤ v ^ 2 by gcongr]
    ring
  have heven : Even (v - u) := by
    obtain ⟨j, hj⟩ := hoddU
    obtain ⟨k, hk⟩ := hoddV
    exact ⟨k - j, by omega⟩
  refine ⟨u, v, hu, huv, hcop, heven, by omega, ?_⟩
  calc
    _ ≤ rad (u * (u + v) * v) * (v - u) :=
      square_radical_factor hu (hu.trans huv) (by omega) hd hfac
    _ = rad (u * v * (u + v)) * (v - u) := by rw [Nat.mul_right_comm u (u + v) v]
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

/-- The even-difference branch is also equivalent to ABC.  The two odd members
of the coprime triple a,b,a+b serve as the square roots. -/
theorem evenDifferenceSquareBound_iff_endpoint :
    SquareBoundOn (fun u v => Even (v - u)) ↔ Endpoint := by
  constructor
  · intro h
    apply endpoint_of_lifts h
    intro a b ha hb hab
    by_cases eb : Even b
    · apply sum_lift ha hb hab
      simpa using eb
    by_cases ea : Even a
    · apply swap_lift
      apply sum_lift hb ha hab.symm
      simpa using ea
    have oa : Odd a := Nat.not_even_iff_odd.mp ea
    have ob : Odd b := Nat.not_even_iff_odd.mp eb
    rcases lt_trichotomy a b with hab' | heq | hba'
    · exact odd_summands_lift ha hab' hab oa ob
    · subst b
      have ha1 : a = 1 := by simpa [Nat.Coprime] using hab
      subst a
      refine ⟨1, 3, by decide, by decide, by decide, by decide, by decide, ?_⟩
      change rad 72 ≤ rad 2 * 4
      have h72 : rad 72 = 6 := by
        change ((2 ^ 3 * 3 ^ 2 : ℕ).primeFactors).prod id = 6
        rw [Nat.primeFactors_mul (by decide : (2 : ℕ) ^ 3 ≠ 0) (by decide : (3 : ℕ) ^ 2 ≠ 0),
          Nat.primeFactors_pow 2 (by decide : (3 : ℕ) ≠ 0),
          Nat.primeFactors_pow 3 (by decide : (2 : ℕ) ≠ 0),
          Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
        decide
      rw [h72]
      norm_num [rad, Nat.prime_two.primeFactors]
    · exact swap_lift (odd_summands_lift hb hba' hab.symm ob oa)
  · intro h ε hε
    obtain ⟨K, hK⟩ := squareBound_of_endpoint h ε hε
    exact ⟨K, fun u v hu huv hcop _ => hK u v hu huv hcop⟩

private def sqRad (u v : ℕ) := rad (u ^ 2 * (v ^ 2 - u ^ 2) * v ^ 2)
private def fullRad (u v : ℕ) := rad u * rad v * rad (v - u) * rad (v + u)
private def halfRad (u v : ℕ) := rad u * rad v * rad ((v - u) / 2) * rad ((v + u) / 2)

private theorem rad_coprime_mul {m n : ℕ} (h : m.Coprime n) :
    rad (m * n) = rad m * rad n := by
  simpa [rad, h.gcd_eq_one] using Nat.prod_primeFactors_gcd_mul_prod_primeFactors_mul m n id

private theorem sqRad_factor {u v : ℕ} (hu : 0 < u) (huv : u < v) :
    sqRad u v = rad ((u * v) * ((v - u) * (v + u))) := by
  have hv : 0 < v := hu.trans huv
  have hd : 0 < v - u := Nat.sub_pos_of_lt huv
  have hfactor : v ^ 2 - u ^ 2 = (v - u) * (v + u) := by
    zify [huv.le, show u ^ 2 ≤ v ^ 2 by gcongr]
    ring
  unfold sqRad rad
  apply congrArg (fun s : Finset ℕ => s.prod id)
  rw [hfactor]
  simp (disch := positivity) only [Nat.primeFactors_mul, Nat.primeFactors_pow]
  ext p
  simp only [Finset.mem_union]
  tauto

private theorem fullRad_bounds {u v : ℕ} (hu : 0 < u) (huv : u < v) (hcop : u.Coprime v) :
    sqRad u v ≤ fullRad u v ∧ fullRad u v ≤ 2 * sqRad u v := by
  let d := v - u
  let s := v + u
  have hd : 0 < d := Nat.sub_pos_of_lt huv
  have hud : u.Coprime d := (Nat.coprime_sub_self_right huv.le).mpr hcop
  have hvd : v.Coprime d := (Nat.coprime_self_sub_right huv.le).mpr hcop.symm
  have hus : u.Coprime s := Nat.coprime_add_self_right.mpr hcop
  have hvs : v.Coprime s := Nat.coprime_self_add_right.mpr hcop.symm
  have hprod : (u * v).Coprime (d * s) := by
    rw [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
    exact ⟨⟨hud, hus⟩, ⟨hvd, hvs⟩⟩
  have hsq : sqRad u v = rad u * rad v * rad (d * s) := by
    rw [sqRad_factor hu huv, rad_coprime_mul hprod, rad_coprime_mul hcop]
  have hg : d.gcd s ∣ 2 := by
    have hdiv := Nat.dvd_sub (Nat.gcd_dvd_right d s) (Nat.gcd_dvd_left d s)
    rw [show s - d = 2 * u by dsimp [s, d]; omega] at hdiv
    exact (hud.symm.coprime_dvd_left (Nat.gcd_dvd_left d s)).dvd_of_dvd_mul_right hdiv
  have hradG : rad (d.gcd s) ≤ 2 :=
    (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left s hd) (Nat.prod_primeFactors_dvd _)).trans
      (Nat.le_of_dvd (by decide) hg)
  have hmul : rad (d.gcd s) * rad (d * s) = rad d * rad s :=
    Nat.prod_primeFactors_gcd_mul_prod_primeFactors_mul d s id
  have hexact : fullRad u v = rad (d.gcd s) * sqRad u v := by
    change rad u * rad v * rad d * rad s = _
    rw [hsq]
    calc
      _ = (rad u * rad v) * (rad d * rad s) := by ring
      _ = _ := by rw [← hmul]; ring
  rw [hexact]
  exact ⟨Nat.le_mul_of_pos_left _ (rad_pos _), Nat.mul_le_mul_right _ hradG⟩

private theorem rad_le_of_dvd {a b : ℕ} (hb : 0 < b) (h : a ∣ b) : rad a ≤ rad b :=
  Nat.le_of_dvd (rad_pos _) (Finset.prod_dvd_prod_of_subset _ _ id (Nat.primeFactors_mono h hb.ne'))

private theorem halfRad_bounds {u v : ℕ} (hu : 0 < u) (huv : u < v) (heven : Even (v - u)) :
    halfRad u v ≤ fullRad u v ∧ fullRad u v ≤ 4 * halfRad u v := by
  obtain ⟨m, hm⟩ := heven
  have hmpos : 0 < m := by omega
  have hb (k : ℕ) (hk : 0 < k) : rad k ≤ rad (2 * k) ∧ rad (2 * k) ≤ 2 * rad k := by
    refine ⟨rad_le_of_dvd (by positivity) (dvd_mul_left k 2), ?_⟩
    have h2 : rad 2 = 2 := by simp [rad, Nat.prime_two.primeFactors]
    simpa only [h2] using rad_mul_le 2 k
  have hd := hb m hmpos
  have hs := hb (m + u) (by omega)
  unfold halfRad fullRad
  rw [show (v - u) / 2 = m by omega,
    show (v + u) / 2 = m + u by omega, show v - u = 2 * m by omega,
    show v + u = 2 * (m + u) by omega]
  constructor
  · gcongr <;> first | exact hd.1 | exact hs.1
  · calc
      _ ≤ rad u * rad v * (2 * rad m) * (2 * rad (m + u)) := by
        gcongr <;> first | exact hd.2 | exact hs.2
      _ = _ := by ring

private def weightedBound (P : ℕ → ℕ → Prop) (A : ℕ → ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ u v : ℕ, 0 < u → u < v → u.Coprime v → P u v →
    Real.log ((v ^ 2 : ℕ) : ℝ) ≤ (1 + ε) * Real.log (A u v : ℝ) + K

private theorem compareBound {P : ℕ → ℕ → Prop} {A B : ℕ → ℕ → ℕ} {k : ℕ} (hk : 0 < k)
    (hap : ∀ u v, 0 < A u v) (hbp : ∀ u v, 0 < B u v)
    (cmp : ∀ u v, 0 < u → u < v → u.Coprime v → P u v → A u v ≤ k * B u v) :
    weightedBound P A → weightedBound P B := by
  intro h ε hε
  obtain ⟨K, hK⟩ := h ε hε
  refine ⟨K + (1 + ε) * Real.log (k : ℝ), ?_⟩
  intro u v hu huv hcop hp
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have haR : (0 : ℝ) < (A u v : ℝ) := by exact_mod_cast hap u v
  have hbR : (0 : ℝ) < (B u v : ℝ) := by exact_mod_cast hbp u v
  have hlog : Real.log (A u v : ℝ) ≤ Real.log (k : ℝ) + Real.log (B u v : ℝ) := by
    rw [← Real.log_mul hkR.ne' hbR.ne']
    exact Real.log_le_log haR (by exact_mod_cast cmp u v hu huv hcop hp)
  have hs := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 1 + ε by linarith)
  nlinarith only [hK u v hu huv hcop hp, hs]

private theorem sqRad_pos (u v : ℕ) : 0 < sqRad u v := rad_pos _
private theorem fullRad_pos (u v : ℕ) : 0 < fullRad u v :=
  mul_pos (mul_pos (mul_pos (rad_pos _) (rad_pos _)) (rad_pos _)) (rad_pos _)
private theorem halfRad_pos (u v : ℕ) : 0 < halfRad u v :=
  mul_pos (mul_pos (mul_pos (rad_pos _) (rad_pos _)) (rad_pos _)) (rad_pos _)

/-- The exact four-factor odd-difference cut from the desk. -/
theorem oddFactored_iff_endpoint : OddFactored ↔ Endpoint := by
  refine Iff.trans ?_ oddDifferenceSquareBound_iff_endpoint
  change weightedBound (fun u v => Odd (v - u)) fullRad ↔ weightedBound _ sqRad
  constructor
  · refine compareBound (k := 2) (by decide) fullRad_pos sqRad_pos ?_
    exact fun _ _ hu huv hcop _ => (fullRad_bounds hu huv hcop).2
  · refine compareBound (k := 1) (by decide) sqRad_pos fullRad_pos ?_
    intro u v hu huv hcop _
    simpa using (fullRad_bounds hu huv hcop).1

/-- The exact four-factor even-difference cut, with the root sum and difference divided by two. -/
theorem evenFactored_iff_endpoint : EvenFactored ↔ Endpoint := by
  refine Iff.trans ?_ evenDifferenceSquareBound_iff_endpoint
  change weightedBound (fun u v => Even (v - u)) halfRad ↔ weightedBound _ sqRad
  constructor
  · refine compareBound (k := 2) (by decide) halfRad_pos sqRad_pos ?_
    intro u v hu huv hcop hp
    exact (halfRad_bounds hu huv hp).1.trans (fullRad_bounds hu huv hcop).2
  · refine compareBound (k := 4) (by decide) sqRad_pos halfRad_pos ?_
    intro u v hu huv hcop hp
    exact (fullRad_bounds hu huv hcop).1.trans (halfRad_bounds hu huv hp).2

end JoshiSquareAudit

namespace JoshiSquareAudit

/-- Ordered coprime roots for the two factored height bounds. -/
def ParityRoots (P : ℕ → Prop) :=
  {w : ℕ × ℕ // 0 < w.1 ∧ w.1 < w.2 ∧ w.1.Coprime w.2 ∧ P (w.2 - w.1)}

private theorem coprime_sum_difference {u v : ℕ} (huv : u < v)
    (hcop : u.Coprime v) (hodd : Odd (v - u)) : (v - u).Coprime (v + u) := by
  let d := v - u
  let s := v + u
  have hud : u.Coprime d := (Nat.coprime_sub_self_right huv.le).mpr hcop
  have hdiv := Nat.dvd_sub (Nat.gcd_dvd_right d s) (Nat.gcd_dvd_left d s)
  rw [show s - d = 2 * u by dsimp [s, d]; omega] at hdiv
  have htwo := (hud.symm.coprime_dvd_left (Nat.gcd_dvd_left d s)).dvd_of_dvd_mul_right hdiv
  change d.gcd s = 1
  rcases (Nat.dvd_prime Nat.prime_two).mp htwo with h | h
  · exact h
  · have hdvd : 2 ∣ d := h ▸ Nat.gcd_dvd_left d s
    obtain ⟨j, hj⟩ := hodd
    change 2 ∣ v - u at hdvd
    omega

private theorem coprime_half_sum_difference {u v : ℕ} (huv : u < v)
    (hcop : u.Coprime v) (he : Even (v - u)) :
    ((v - u) / 2).Coprime ((v + u) / 2) := by
  obtain ⟨m, hm⟩ := he
  let x := (v - u) / 2
  let y := (v + u) / 2
  have hd : y - x = u := by dsimp [x, y]; omega
  have hs : y + x = v := by dsimp [x, y]; omega
  have hx := Nat.gcd_dvd_left x y
  have hy := Nat.gcd_dvd_right x y
  have hdu : x.gcd y ∣ u := hd ▸ Nat.dvd_sub hy hx
  have hdv : x.gcd y ∣ v := hs ▸ dvd_add hy hx
  exact Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd hdu hdv : x.gcd y ∣ 1)

/-- Sum and difference exchange the odd- and even-difference families.
The inverse takes the half-difference and half-sum. -/
def parityRootEquiv : ParityRoots Odd ≃ ParityRoots Even where
  toFun z := by
    rcases z with ⟨⟨u, v⟩, hu, huv, hc, ho⟩
    exact ⟨(v - u, v + u), by dsimp; omega, by dsimp; omega,
      coprime_sum_difference huv hc ho, ⟨u, by dsimp; omega⟩⟩
  invFun z := by
    rcases z with ⟨⟨u, v⟩, hu, huv, hc, he⟩
    change Even (v - u) at he
    have hemod : (v - u) % 2 = 0 := Nat.even_iff.mp he
    have huodd : Odd u := by
      rw [Nat.odd_iff]
      by_contra h
      have hu2 : 2 ∣ u := by omega
      have hv2 : 2 ∣ v := by omega
      have hfalse : 2 ∣ 1 := hc ▸ Nat.dvd_gcd hu2 hv2
      norm_num at hfalse
    exact ⟨((v - u) / 2, (v + u) / 2), by dsimp; omega, by dsimp; omega,
      coprime_half_sum_difference huv hc he,
      by change Odd ((v + u) / 2 - (v - u) / 2); rwa [show (v + u) / 2 - (v - u) / 2 = u by omega]⟩
  left_inv z := by
    rcases z with ⟨⟨u, v⟩, hu, huv, hc, ho⟩
    apply Subtype.ext
    change ((v + u - (v - u)) / 2, (v + u + (v - u)) / 2) = (u, v)
    apply Prod.ext <;> dsimp <;> omega
  right_inv z := by
    rcases z with ⟨⟨u, v⟩, hu, huv, hc, ⟨m, hm⟩⟩
    change v - u = m + m at hm
    apply Subtype.ext
    change ((v + u) / 2 - (v - u) / 2, (v + u) / 2 + (v - u) / 2) = (u, v)
    apply Prod.ext <;> dsimp <;> omega

/-- The four factors in the frozen bounds are permuted. This holds for any weight. -/
theorem parityRoot_weights (w : ℕ → ℕ) (z : ParityRoots Odd) :
    let (u, v) := z.val
    let (r, s) := (parityRootEquiv z).val
    w r * w s * w ((s - r) / 2) * w ((s + r) / 2) = w u * w v * w (v - u) * w (v + u) := by
  rcases z with ⟨⟨u, v⟩, hu, huv, hc, ho⟩
  change w (v - u) * w (v + u) * w ((v + u-(v - u)) / 2) * w ((v + u+(v - u)) / 2) = _
  rw [show (v + u-(v - u)) / 2 = u by omega, show (v + u+(v - u)) / 2 = v by omega]
  ac_rfl

theorem parityRoot_height (z : ParityRoots Odd) :
    z.val.2 < (parityRootEquiv z).val.2 ∧ (parityRootEquiv z).val.2 < 2 * z.val.2 := by
  rcases z with ⟨⟨u, v⟩, hu, huv, hc, ho⟩
  change v < v + u ∧ v + u < 2 * v
  omega

end JoshiSquareAudit
