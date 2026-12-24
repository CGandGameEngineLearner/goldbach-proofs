import Mathlib
import Conjectures.MathEncyclopedia.ExactRank30.Defs

open Polynomial WeierstrassCurve WeierstrassCurve.Affine

namespace Conjectures.MathEncyclopedia.ExactRank30

namespace Lower

def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | fuel + 1, b, e, m, acc =>
    if e = 0 then acc
    else powModAux fuel (b * b % m) (e / 2) m (if e % 2 = 1 then acc * b % m else acc)

def powMod (a e m : ℕ) : ℕ := powModAux e a e m 1

theorem powModAux_modEq (m : ℕ) : ∀ fuel b e acc : ℕ, e < 2 ^ fuel →
    powModAux fuel b e m acc ≡ acc * b ^ e [MOD m] := by
  intro fuel
  induction fuel with
  | zero =>
    intro b e acc h
    have he : e = 0 := by simpa using h
    subst he
    simp [powModAux, Nat.ModEq]
  | succ n ih =>
    intro b e acc h
    simp only [powModAux]
    split_ifs with h0 h1
    · subst h0
      simp [Nat.ModEq]
    · have hlt : e / 2 < 2 ^ n := by
        rw [pow_succ] at h
        omega
      refine (ih _ _ _ hlt).trans ?_
      have hpow : b ^ e = (b * b) ^ (e / 2) * b := by
        rw [← pow_two, ← pow_mul, ← pow_succ]
        congr 1
        omega
      rw [hpow, ← mul_assoc, mul_right_comm]
      exact (Nat.mod_modEq _ _).mul ((Nat.mod_modEq _ _).pow _)
    · have hlt : e / 2 < 2 ^ n := by
        rw [pow_succ] at h
        omega
      refine (ih _ _ _ hlt).trans ?_
      have hpow : b ^ e = (b * b) ^ (e / 2) := by
        rw [← pow_two, ← pow_mul]
        congr 1
        omega
      rw [hpow]
      exact (Nat.ModEq.refl _).mul ((Nat.mod_modEq _ _).pow _)

theorem powMod_modEq (a e m : ℕ) : powMod a e m ≡ a ^ e [MOD m] := by
  have h := powModAux_modEq m e a e 1 Nat.lt_two_pow_self
  rw [one_mul] at h
  exact h

def gI (x : ℤ) : ℤ :=
  x * x * x + x * x - 3228304564166696785337518400971747855236939151916843761828888880 * x
    + 73670908105027748206942683265556686408682622908883237555764712993774693011662614867268664920128

def dgI (x : ℤ) : ℤ :=
  3 * (x * x) + 2 * x - 3228304564166696785337518400971747855236939151916843761828888880

def gHom (n d : ℤ) : ℤ :=
  n * n * n + d * d * (n * n)
    - 3228304564166696785337518400971747855236939151916843761828888880 * (d * d * d * d) * n
    + 73670908105027748206942683265556686408682622908883237555764712993774693011662614867268664920128
      * (d * d * d * d * d * d)

theorem eval_gZ (x : ℤ) : gZ.eval x = gI x := by
  simp only [gZ, gI, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat]
  ring

theorem eval_derivative_gZ (x : ℤ) : (derivative gZ).eval x = dgI x := by
  unfold gZ dgI
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_X_pow, derivative_X,
    derivative_ofNat, eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_ofNat,
    eval_zero, eval_one]
  push_cast
  ring

def chiT (p : ℕ) (a : ℤ) : ℕ := powMod (a % (p : ℤ)).toNat (p / 2) p % p

def chi (p : ℕ) (a : ℤ) : ℤ :=
  if chiT p a = 1 then 1 else if chiT p a + 1 = p then -1 else 0

def psi (L : List (ℕ × ℤ)) (x : ℤ × ℤ) : ℤ := (L.map fun q => chi q.1 (x.1 - x.2 * q.2)).prod

theorem chi_eq_legendreSym (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (a : ℤ) :
    chi p a = legendreSym p a := by
  have hp : p.Prime := Fact.out
  have hpos : 0 < p := hp.pos
  have h3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hT : ((chiT p a : ℕ) : ZMod p) = ((legendreSym p a : ℤ) : ZMod p) := by
    have hpm : powMod (a % (p : ℤ)).toNat (p / 2) p % p =
        (a % (p : ℤ)).toNat ^ (p / 2) % p := powMod_modEq _ _ _
    rw [legendreSym.eq_pow, chiT, hpm, ZMod.natCast_mod, Nat.cast_pow]
    congr 1
    have h0 : 0 ≤ a % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hpos.ne')
    calc (((a % (p : ℤ)).toNat : ℕ) : ZMod p)
        = (((a % (p : ℤ)).toNat : ℤ) : ZMod p) := (Int.cast_natCast _).symm
      _ = ((a % (p : ℤ) : ℤ) : ZMod p) := by rw [Int.toNat_of_nonneg h0]
      _ = (a : ZMod p) := ZMod.intCast_mod a p
  have hlt : chiT p a < p := Nat.mod_lt _ hpos
  rcases quadraticChar_isQuadratic (ZMod p) (a : ZMod p) with h | h | h
  · have hl : legendreSym p a = 0 := h
    rw [hl, Int.cast_zero, ZMod.natCast_eq_zero_iff] at hT
    have h0 : chiT p a = 0 := Nat.eq_zero_of_dvd_of_lt hT hlt
    rw [hl, chi, h0, ite_eq_right (show ¬ ((0 : ℕ) = 1) by norm_num),
      ite_eq_right (show ¬ (0 + 1 = p) by omega)]
  · have hl : legendreSym p a = 1 := h
    have hone : ((1 : ℕ) : ZMod p) = 1 := Nat.cast_one
    rw [hl, Int.cast_one, ← hone, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hlt,
      Nat.mod_eq_of_lt (show 1 < p by omega)] at hT
    rw [hl, chi, ite_eq_left hT]
  · have hl : legendreSym p a = -1 := h
    have hT' : ((chiT p a + 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_add, hT, hl, Int.cast_neg, Int.cast_one, Nat.cast_one, neg_add_cancel]
    rw [ZMod.natCast_eq_zero_iff] at hT'
    have hle : p ≤ chiT p a + 1 := Nat.le_of_dvd (by omega) hT'
    have heq : chiT p a + 1 = p := by omega
    have hne : ¬ (chiT p a = 1) := by omega
    rw [hl, chi, ite_eq_right hne, ite_eq_left heq]

def Good (ℓ : ℕ) (r : ℤ) : Prop :=
  Nat.Prime ℓ ∧ ℓ ≠ 2 ∧ (ℓ : ℤ) ∣ gI r ∧ ¬ (ℓ : ℤ) ∣ dgI r

theorem aeval_intCast_padic (p : ℕ) [Fact p.Prime] (F : ℤ[X]) (r : ℤ) :
    aeval (r : ℤ_[p]) F = ((F.eval r : ℤ) : ℤ_[p]) := by
  rw [aeval_def, eval₂_at_intCast, eq_intCast, Int.cast_id]

theorem exists_padic_root {p : ℕ} [Fact p.Prime] {r : ℤ} (h0 : (p : ℤ) ∣ gI r)
    (h1 : ¬ (p : ℤ) ∣ dgI r) :
    ∃ ρ : ℤ_[p], aeval ρ gZ = 0 ∧ ‖ρ - (r : ℤ_[p])‖ < 1 := by
  have hd : ‖aeval (r : ℤ_[p]) (derivative gZ)‖ = 1 := by
    rw [aeval_intCast_padic, eval_derivative_gZ, PadicInt.norm_intCast_eq_one_iff]
    exact ((Nat.prime_iff_prime_int.mp Fact.out).coprime_iff_not_dvd.mpr h1).symm
  have hn : ‖aeval (r : ℤ_[p]) gZ‖ < 1 := by
    rw [aeval_intCast_padic, eval_gZ, PadicInt.norm_int_lt_one_iff_dvd]
    exact h0
  obtain ⟨z, hz, hzr, -⟩ := hensels_lemma (F := gZ) (a := (r : ℤ_[p]))
    (by rw [hd, one_pow]; exact hn)
  rw [hd] at hzr
  exact ⟨z, hz, hzr⟩

theorem isSquare_zmod_of_isSquare {p : ℕ} [Fact p.Prime] {r : ℤ} (h0 : (p : ℤ) ∣ gI r)
    (h1 : ¬ (p : ℤ) ∣ dgI r) (S : Multiset (ℤ × ℤ))
    (hS : IsSquare ((S.map fun x : ℤ × ℤ =>
        AdjoinRoot.of E.f (x.1 : ℚ) - AdjoinRoot.of E.f (x.2 : ℚ) * θ).prod)) :
    IsSquare ((S.map fun x : ℤ × ℤ => ((x.1 - x.2 * r : ℤ) : ZMod p)).prod) := by
  obtain ⟨ρ, hρ, hρr⟩ := exists_padic_root h0 h1
  have hroot : E.f.eval₂ (algebraMap ℚ ℚ_[p]) (ρ : ℚ_[p]) = 0 := by
    have h := congrArg (PadicInt.Coe.ringHom (p := p)) hρ
    rw [aeval_def, hom_eval₂, map_zero] at h
    have hc : (algebraMap ℚ ℚ_[p]).comp (algebraMap ℤ ℚ) =
        (PadicInt.Coe.ringHom (p := p)).comp (algebraMap ℤ ℤ_[p]) := RingHom.ext_int _ _
    rw [f_eq_map, eval₂_map, hc]
    exact h
  obtain ⟨φ, hφof, hφroot⟩ : ∃ φ : K →+* ℚ_[p],
      (∀ q : ℚ, φ (AdjoinRoot.of E.f q) = algebraMap ℚ ℚ_[p] q) ∧ φ θ = (ρ : ℚ_[p]) :=
    ⟨AdjoinRoot.lift (algebraMap ℚ ℚ_[p]) (ρ : ℚ_[p]) hroot,
      fun q => AdjoinRoot.lift_of hroot, AdjoinRoot.lift_root hroot⟩
  have hφ : ∀ x : ℤ × ℤ, φ (AdjoinRoot.of E.f (x.1 : ℚ) - AdjoinRoot.of E.f (x.2 : ℚ) * θ) =
      (((x.1 : ℤ_[p]) - (x.2 : ℤ_[p]) * ρ : ℤ_[p]) : ℚ_[p]) := by
    intro x
    rw [map_sub, map_mul, hφof, hφof, hφroot, map_intCast, map_intCast,
      PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_intCast, PadicInt.coe_intCast]
  have hprod : φ ((S.map fun x : ℤ × ℤ =>
        AdjoinRoot.of E.f (x.1 : ℚ) - AdjoinRoot.of E.f (x.2 : ℚ) * θ).prod) =
      ((S.map fun x : ℤ × ℤ => (((x.1 : ℤ_[p]) - (x.2 : ℤ_[p]) * ρ : ℤ_[p]) : ℚ_[p])).prod) := by
    rw [map_multiset_prod, Multiset.map_map]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun x _ => hφ x)
  have hT : (PadicInt.Coe.ringHom (p := p))
      ((S.map fun x : ℤ × ℤ => (x.1 : ℤ_[p]) - (x.2 : ℤ_[p]) * ρ).prod) =
      ((S.map fun x : ℤ × ℤ => (((x.1 : ℤ_[p]) - (x.2 : ℤ_[p]) * ρ : ℤ_[p]) : ℚ_[p])).prod) := by
    refine (map_multiset_prod (PadicInt.Coe.ringHom (p := p)) _).trans ?_
    exact congrArg Multiset.prod (Multiset.map_map _ _ _)
  obtain ⟨w, hw⟩ := hS
  obtain ⟨T, hTdef⟩ : ∃ T : ℤ_[p],
      T = (S.map fun x : ℤ × ℤ => (x.1 : ℤ_[p]) - (x.2 : ℤ_[p]) * ρ).prod := ⟨_, rfl⟩
  rw [← hTdef] at hT
  have hTc : (T : ℚ_[p]) = φ w * φ w := by
    rw [← map_mul, ← hw, hprod]
    exact hT
  have hc : ‖φ w‖ ≤ 1 := by
    have hsq : ‖φ w‖ * ‖φ w‖ ≤ 1 := by
      rw [← norm_mul, ← hTc]
      exact T.2
    by_contra hcon
    have hcon' : 1 < ‖φ w‖ := not_le.mp hcon
    nlinarith [mul_pos (sub_pos.mpr hcon') (sub_pos.mpr hcon')]
  obtain ⟨c, hcdef⟩ : ∃ c : ℤ_[p], (c : ℚ_[p]) = φ w := ⟨⟨φ w, hc⟩, rfl⟩
  have hTsq : T = c * c := by
    apply PadicInt.ext
    rw [PadicInt.coe_mul, hcdef]
    exact hTc
  have hρ' : PadicInt.toZMod (ρ - (r : ℤ_[p])) = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal,
      PadicInt.mem_nonunits]
    exact hρr
  have hz : PadicInt.toZMod T = (S.map fun x : ℤ × ℤ => ((x.1 - x.2 * r : ℤ) : ZMod p)).prod := by
    rw [hTdef, map_multiset_prod, Multiset.map_map]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun x _ => ?_)
    show PadicInt.toZMod ((x.1 : ℤ_[p]) - (x.2 : ℤ_[p]) * ρ) = ((x.1 - x.2 * r : ℤ) : ZMod p)
    have hx : (x.1 : ℤ_[p]) - (x.2 : ℤ_[p]) * ρ =
        ((x.1 - x.2 * r : ℤ) : ℤ_[p]) - (x.2 : ℤ_[p]) * (ρ - (r : ℤ_[p])) := by
      push_cast
      ring
    rw [hx, map_sub, map_mul, hρ', mul_zero, sub_zero, map_intCast]
  rw [← hz, hTsq, map_mul]
  exact ⟨_, rfl⟩

theorem chi_prod_eq_zero_or_one {q : ℕ × ℤ} (hq : Good q.1 q.2) (S : Multiset (ℤ × ℤ))
    (hS : IsSquare ((S.map fun x : ℤ × ℤ =>
        AdjoinRoot.of E.f (x.1 : ℚ) - AdjoinRoot.of E.f (x.2 : ℚ) * θ).prod)) :
    (S.map fun x : ℤ × ℤ => chi q.1 (x.1 - x.2 * q.2)).prod = 0 ∨
      (S.map fun x : ℤ × ℤ => chi q.1 (x.1 - x.2 * q.2)).prod = 1 := by
  obtain ⟨hp, hp2, h0, h1⟩ := hq
  have : Fact (Nat.Prime q.1) := ⟨hp⟩
  have hsq := isSquare_zmod_of_isSquare h0 h1 S hS
  have heq : (S.map fun x : ℤ × ℤ => chi q.1 (x.1 - x.2 * q.2)).prod =
      legendreSym q.1 ((S.map fun x : ℤ × ℤ => x.1 - x.2 * q.2).prod) := by
    have h := map_multiset_prod (legendreSym.hom q.1) (S.map fun x : ℤ × ℤ => x.1 - x.2 * q.2)
    rw [Multiset.map_map] at h
    have h2 : (S.map fun x : ℤ × ℤ => chi q.1 (x.1 - x.2 * q.2)) =
        S.map (⇑(legendreSym.hom q.1) ∘ fun x : ℤ × ℤ => x.1 - x.2 * q.2) :=
      Multiset.map_congr rfl fun x _ => chi_eq_legendreSym q.1 hp2 (x.1 - x.2 * q.2)
    rw [h2]
    exact h.symm
  rw [heq]
  by_cases hz : (((S.map fun x : ℤ × ℤ => x.1 - x.2 * q.2).prod : ℤ) : ZMod q.1) = 0
  · left
    exact (legendreSym.eq_zero_iff q.1 _).mpr hz
  · right
    rw [legendreSym.eq_one_iff q.1 hz, Int.cast_multiset_prod, Multiset.map_map]
    exact hsq

theorem psi_prod_eq_zero_or_one (L : List (ℕ × ℤ)) (hL : ∀ q ∈ L, Good q.1 q.2)
    (S : Multiset (ℤ × ℤ))
    (hS : IsSquare ((S.map fun x : ℤ × ℤ =>
        AdjoinRoot.of E.f (x.1 : ℚ) - AdjoinRoot.of E.f (x.2 : ℚ) * θ).prod)) :
    (S.map (psi L)).prod = 0 ∨ (S.map (psi L)).prod = 1 := by
  induction L with
  | nil =>
    right
    have h1 : psi [] = fun _ => 1 := by
      funext x
      simp [psi]
    rw [h1]
    simp
  | cons q L ih =>
    have hq := hL q List.mem_cons_self
    have ih' := ih fun q' hq' => hL q' (List.mem_cons_of_mem _ hq')
    have hsplit : (S.map (psi (q :: L))).prod =
        (S.map fun x : ℤ × ℤ => chi q.1 (x.1 - x.2 * q.2)).prod * (S.map (psi L)).prod := by
      rw [← Multiset.prod_map_mul]
      refine congrArg Multiset.prod (Multiset.map_congr rfl fun x _ => ?_)
      simp [psi]
    have hchi := chi_prod_eq_zero_or_one hq S hS
    rw [hsplit]
    rcases hchi with h | h <;> rcases ih' with h' | h' <;> rw [h, h'] <;> norm_num

def Ns : List ℤ :=
  [-19044816639564553135916213063624,
    -56633690158166265878355117706184,
    -46090669433586249681692521328264,
    -819358127708905078848488198264,
    15597296204910114130141731648376,
    599405473151905339480032301157536,
    961760962938364536929303884766776,
    233784219676682999903768417505784,
    102570646408585917835381839717376,
    102883540314455695556811479976376,
    19825658361187824918336401358387256,
    2903859287976417177910738681320376,
    83208764547778707988543317496,
    316209273329634260082104593545784,
    -44928981362651101554142039123544,
    33449825355091261261340958102456,
    8046634862572152774430036098136,
    20110781761139577843189433336830904,
    98596577070260662113756273766216,
    -48845557682436172100035267874264,
    31194769560691815284303124427072504,
    348631971262962137013755224180864,
    30786757706172245427369935940751,
    981237121392165295258674984419704,
    -1375512305297568636146477425304,
    2176847231669361157617805080376,
    81144865538608157215776681968666104,
    -102232652816072078963100973874402359496,
    18185059495455317534148450136087395198424,
    6836656260185627094480216410738344]

def Ms : List ℤ :=
  [358114123694263771402133216462218238703109056000,
    273598674034013653639722800994395277712042913280,
    -352920560186856875901912458711349403332068205120,
    -276252593859621552797207215959167259260115615120,
    164658822822979356999444763434713602250045400000,
    -14611541825186308445759626336475667948431404695720,
    29775534592129286495275085670033388580710216243200,
    -2313163017577931330905321290903980935900730662400,
    -906454890606391795742456424446215433835441957000,
    -911348524035744305410792629104362359893118864000,
    2791512941961582532308373359685319636306252603343360,
    -156451905071631302151346076506752469044627526224000,
    270928561519031950619711335113205563765299499840,
    -1623857771616251382474046258431517603095642097600,
    -357800365272587961336513420828859502212639319760,
    -55779804918926390303308578755641485870056261760,
    219578974955456095500008051232155777458381930080,
    -933430813131166076277690043929002298570178918080000,
    844900322550270438394427272380187868358960703920,
    338849804929279884100990994050317148047693783120,
    -5534960364550581339315869425572769453327068774349440,
    2217115030334725281178303715304440590613451543080,
    58841476683003015635939735479019645493983346000,
    10772008230563330713856551084706542613223225451008,
    -279479656222233760329111021828320918679470603760,
    -258173774033814654131873092258933454440467744000,
    -196745879217974147433000090921230282036583636496706880,
    597656396656267273763979862347476652379553284300831756800,
    -1163094110634556260183818966340441145895999285622419870462880,
    211602113371266392521587023407197354597225050437200]

def Ds : List ℤ :=
  [1, 1, 1, 1, 1, 1, 1, 3, 1, 1, 1, 1, 1, 3, 1, 1, 1, 23, 1, 1, 37, 3, 1, 5, 1, 1, 97, 1327, 19963, 13]

def nP (i : Fin 30) : ℤ := Ns.getD i 0

def mP (i : Fin 30) : ℤ := Ms.getD i 0

def dP (i : Fin 30) : ℤ := Ds.getD i 1

def d2P (i : Fin 30) : ℤ := dP i * dP i

def xPair (i : Fin 30) : ℤ × ℤ := (nP i, d2P i)

def chars : List (ℕ × ℤ) :=
  [(29, 16), (43, 38), (61, 30), (61, 49), (79, 35), (89, 78), (97, 0), (101, 44), (101, 69), (103, 72), (113, 56), (127, 26), (131, 94), (137, 119), (151, 17), (173, 21), (193, 43), (197, 168), (211, 68), (211, 70), (223, 140), (223, 215), (227, 113), (229, 16), (239, 180), (241, 30), (241, 81), (257, 227), (263, 25), (269, 32)]

def charOf (j : Fin 30) : ℕ × ℤ := chars.getD j (29, 16)

def signMat : List (List Bool) :=
  [[true, false, true, false, false, false, false, true, true, false, true, true, true, true, false, true, true, true, false, true, true, true, true, false, false, true, true, true, true, false],
   [false, true, true, true, false, false, false, false, false, false, false, true, false, false, false, true, false, true, true, false, false, true, true, true, false, false, false, false, false, true],
   [true, true, true, false, false, false, true, false, false, false, false, false, false, false, false, false, true, true, true, false, true, false, false, false, false, true, true, false, false, false],
   [true, true, false, false, true, false, false, true, false, true, false, true, false, true, true, true, true, false, false, false, true, false, true, true, true, false, false, false, false, false],
   [true, false, true, false, false, true, false, false, false, true, false, true, true, true, true, true, false, false, true, true, true, true, true, false, true, true, true, false, false, false],
   [true, true, false, false, true, false, false, true, true, false, true, true, false, true, true, true, false, false, true, false, true, false, false, false, true, true, true, false, true, false],
   [false, true, true, true, true, true, true, true, false, true, true, false, false, false, true, true, true, true, true, true, true, false, true, true, false, true, false, false, true, true],
   [false, true, true, false, true, true, false, false, true, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, true, false, false, false],
   [false, true, true, false, false, true, true, true, true, true, true, true, false, false, false, true, true, true, false, false, true, false, true, false, true, false, true, false, false, false],
   [false, false, false, true, false, true, false, true, false, false, false, true, false, true, true, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false],
   [true, true, true, true, true, true, true, false, false, true, true, false, true, false, false, true, true, false, true, false, true, true, false, true, false, true, false, true, true, false],
   [false, false, false, true, false, true, true, true, false, false, true, true, true, true, true, true, true, false, false, true, false, false, false, false, false, true, true, false, false, true],
   [false, true, true, true, false, true, true, true, true, true, false, false, true, false, true, true, false, false, false, true, true, false, true, true, true, false, true, false, false, false],
   [false, false, false, false, true, true, false, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, false, false, true, true, true, true],
   [true, true, false, false, true, true, true, false, true, true, true, true, false, false, true, true, false, true, false, false, false, true, true, false, false, true, false, true, false, false],
   [false, true, true, true, true, false, true, true, false, false, false, true, true, true, true, false, false, false, false, false, false, true, true, true, false, true, true, false, false, false],
   [false, true, false, true, false, false, true, false, true, true, true, false, true, false, true, true, false, false, false, true, false, false, false, true, false, true, false, true, false, true],
   [true, false, false, true, false, true, true, true, false, true, false, false, false, false, false, true, true, false, false, false, true, true, true, true, true, false, false, false, false, true],
   [false, false, true, true, true, false, false, true, false, false, false, true, true, false, true, true, false, true, true, true, true, true, true, false, false, false, true, true, false, false],
   [true, true, true, false, false, true, true, false, true, false, true, true, true, false, true, true, false, false, false, true, true, false, false, false, false, true, false, true, true, true],
   [false, false, false, false, true, true, true, false, false, true, true, false, true, true, false, false, true, true, true, false, false, true, false, true, true, false, true, false, false, false],
   [true, false, true, true, false, true, true, false, true, true, false, true, false, true, false, true, false, false, false, false, true, false, true, true, false, true, false, false, true, false],
   [false, true, true, true, false, false, true, false, false, true, false, false, true, true, true, true, true, true, false, false, false, true, true, false, true, false, true, true, false, false],
   [true, false, true, false, true, true, false, true, false, true, true, false, false, false, true, true, true, true, true, false, false, true, true, false, true, false, false, false, true, true],
   [false, false, true, false, true, false, true, false, false, false, false, false, false, true, true, false, true, false, false, false, true, true, false, false, false, false, true, true, false, false],
   [false, true, false, true, true, true, false, true, false, true, true, true, false, true, false, false, true, true, false, false, false, false, false, true, false, true, false, false, true, true],
   [false, false, true, true, false, true, true, true, true, true, false, false, true, true, false, true, true, false, true, false, false, false, true, false, false, true, true, true, false, false],
   [false, false, true, true, true, false, true, true, false, false, false, true, false, false, true, true, false, false, false, true, true, false, false, false, false, false, true, false, false, true],
   [false, true, false, false, true, true, false, false, false, false, true, true, true, true, true, true, true, true, false, true, false, false, false, true, true, true, true, true, false, false],
   [false, true, true, false, true, true, true, true, true, false, false, false, true, false, false, false, true, true, false, true, false, false, false, true, true, false, false, false, true, false]]

def signVal (j i : Fin 30) : ℤ :=
  if (signMat.getD j []).getD i false then -1 else 1

def invRows : List (List (Fin 30)) :=
  [[1, 7, 9, 12, 16, 19, 21, 22, 23, 28, 29],
   [0, 1, 2, 3, 5, 8, 10, 11, 12, 16, 19, 22, 28],
   [2, 4, 5, 8, 11, 12, 15, 16, 21, 26],
   [2, 4, 5, 8, 9, 11, 14, 16, 17, 18, 19, 20, 21, 23, 27],
   [2, 3, 5, 7, 9, 10, 12, 13, 14, 16, 18, 19, 24, 25, 28, 29],
   [2, 4, 8, 13, 14, 17, 18, 20, 21, 22, 23, 26, 27, 28, 29],
   [2, 9, 11, 12, 13, 14, 17, 21, 22, 25, 26, 29],
   [1, 2, 3, 5, 6, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 26, 27, 28],
   [0, 2, 3, 5, 7, 8, 9, 16, 17, 20, 23, 24, 25, 28],
   [0, 9, 10, 12, 13, 15, 16, 17, 18, 19, 22, 24, 25, 27, 29],
   [0, 10, 13, 16, 18, 20, 24, 25, 26, 27, 28],
   [0, 1, 2, 4, 8, 9, 12, 13, 17, 19, 21, 24, 25, 26, 27, 28, 29],
   [0, 2, 3, 4, 8, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 23, 25, 29],
   [0, 2, 3, 7, 8, 11, 12, 14, 15, 17, 18, 19, 20, 21, 23, 25, 27, 29],
   [1, 5, 7, 13, 15, 16, 17, 24, 28],
   [2, 4, 5, 8, 9, 10, 17, 18, 23, 24, 25, 27, 28],
   [0, 1, 3, 4, 5, 6, 10, 12, 13, 15, 17, 18, 19, 20, 21, 24, 26, 27, 28, 29],
   [0, 3, 5, 6, 7, 10, 11, 14, 17, 18, 27],
   [1, 5, 6, 9, 12, 13, 17, 18, 19, 23, 24, 25, 27],
   [3, 5, 6, 8, 11, 16, 18, 19, 22, 23, 24, 27, 28],
   [0, 1, 15, 20, 22, 23, 26, 28],
   [2, 4, 5, 7, 8, 12, 14, 17, 20, 22, 23, 26, 28],
   [0, 2, 4, 5, 6, 8, 10, 12, 16, 22, 23, 24, 27, 28, 29],
   [0, 1, 2, 5, 6, 8, 13, 14, 15, 19, 22, 23, 24, 25, 26, 28, 29],
   [8, 10, 12, 13, 15, 16, 17, 19, 20, 22, 23, 24, 26, 27, 28],
   [0, 2, 5, 6, 9, 12, 13, 15, 16, 21, 24, 26, 27, 28, 29],
   [0, 1, 2, 3, 10, 12, 18, 21, 23, 24, 26, 28],
   [4, 5, 6, 8, 10, 11, 12, 15, 16, 17, 19, 21, 22, 24, 25],
   [2, 5, 6, 7, 8, 10, 14, 16, 18, 20, 21, 22, 23, 24, 25, 26, 28, 29],
   [0, 1, 5, 13, 19, 21, 24, 29]]

def LOf (i₀ : Fin 30) : List (ℕ × ℤ) := (invRows.getD i₀ []).map charOf

theorem dP_ne_zero : ∀ i : Fin 30, dP i ≠ 0 := by
  decide

theorem onCurve : ∀ i : Fin 30, mP i * mP i = gHom (nP i) (dP i) := by
  decide +kernel

theorem chi_eq_signVal :
    ∀ j i : Fin 30, chi (charOf j).1 (nP i - d2P i * (charOf j).2) = signVal j i := by
  decide +kernel

theorem cert_sign :
    ∀ i₀ i : Fin 30, ((invRows.getD i₀ []).map fun j => signVal j i).prod =
      if i = i₀ then -1 else 1 := by
  decide +kernel

theorem cert (i₀ i : Fin 30) :
    psi (LOf i₀) (xPair i) = if i = i₀ then -1 else 1 := by
  unfold psi LOf xPair
  rw [List.map_map]
  have h : ((invRows.getD i₀ []).map
      ((fun q : ℕ × ℤ => chi q.1 (nP i - d2P i * q.2)) ∘ charOf)) =
      (invRows.getD i₀ []).map fun j => signVal j i :=
    List.map_congr_left fun j _ => chi_eq_signVal j i
  rw [h]
  exact cert_sign i₀ i

theorem charOf_mem : ∀ j : Fin 30, charOf j ∈ chars := by
  decide

theorem chars_arith :
    ∀ q ∈ chars, q.1 ≠ 2 ∧ gI q.2 % (q.1 : ℤ) = 0 ∧ dgI q.2 % (q.1 : ℤ) ≠ 0 := by
  decide +kernel

theorem chars_prime : ∀ q ∈ chars, Nat.Prime q.1 := by
  intro q hq
  simp only [chars, List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [(by norm_num : Nat.Prime 29),
    (by norm_num : Nat.Prime 43),
    (by norm_num : Nat.Prime 61),
    (by norm_num : Nat.Prime 61),
    (by norm_num : Nat.Prime 79),
    (by norm_num : Nat.Prime 89),
    (by norm_num : Nat.Prime 97),
    (by norm_num : Nat.Prime 101),
    (by norm_num : Nat.Prime 101),
    (by norm_num : Nat.Prime 103),
    (by norm_num : Nat.Prime 113),
    (by norm_num : Nat.Prime 127),
    (by norm_num : Nat.Prime 131),
    (by norm_num : Nat.Prime 137),
    (by norm_num : Nat.Prime 151),
    (by norm_num : Nat.Prime 173),
    (by norm_num : Nat.Prime 193),
    (by norm_num : Nat.Prime 197),
    (by norm_num : Nat.Prime 211),
    (by norm_num : Nat.Prime 211),
    (by norm_num : Nat.Prime 223),
    (by norm_num : Nat.Prime 223),
    (by norm_num : Nat.Prime 227),
    (by norm_num : Nat.Prime 229),
    (by norm_num : Nat.Prime 239),
    (by norm_num : Nat.Prime 241),
    (by norm_num : Nat.Prime 241),
    (by norm_num : Nat.Prime 257),
    (by norm_num : Nat.Prime 263),
    (by norm_num : Nat.Prime 269)]

theorem chars_good : ∀ q ∈ chars, Good q.1 q.2 := fun q hq =>
  ⟨chars_prime q hq, (chars_arith q hq).1, Int.dvd_of_emod_eq_zero (chars_arith q hq).2.1,
    fun h => (chars_arith q hq).2.2 (Int.emod_eq_zero_of_dvd h)⟩

theorem LOf_good (i₀ : Fin 30) : ∀ q ∈ LOf i₀, Good q.1 q.2 := by
  intro q hq
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq
  exact chars_good (charOf j) (charOf_mem j)

end Lower

open Lower

def xQ (i : Fin 30) : ℚ := (nP i : ℚ) / (dP i : ℚ) ^ 2

def yQ (i : Fin 30) : ℚ := (mP i : ℚ) / (dP i : ℚ) ^ 3

theorem equation_pt (i : Fin 30) : E.Equation (xQ i) (yQ i) := by
  rw [equation_iff_eval_f_eq_sq (W := E), eval_f (W := E),
    show E.a₂ = 1 from rfl,
    show E.a₄ = -3228304564166696785337518400971747855236939151916843761828888880 from rfl,
    show E.a₆ = 73670908105027748206942683265556686408682622908883237555764712993774693011662614867268664920128 from rfl]
  have hd : (dP i : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (dP_ne_zero i)
  have hcurve : ((mP i * mP i : ℤ) : ℚ) = ((gHom (nP i) (dP i) : ℤ) : ℚ) :=
    congrArg (Int.cast : ℤ → ℚ) (onCurve i)
  simp only [xQ, yQ, gHom] at hcurve ⊢
  push_cast at hcurve
  field_simp [hd]
  linear_combination -hcurve

noncomputable def pt (i : Fin 30) : E.Point :=
  .some (xQ i) (yQ i) (equation_iff_nonsingular.mp (equation_pt i))

noncomputable def ptUnit (i : Fin 30) : Kˣ :=
  (isUnit_mk_sub_X_of_eval_f_ne_zero (W := E) (eval_f_ne_zero (xQ i))).unit

theorem coe_ptUnit (i : Fin 30) :
    ((ptUnit i : Kˣ) : K) = AdjoinRoot.of E.f (xQ i) - θ := by
  simp only [ptUnit, IsUnit.unit_spec, map_sub, AdjoinRoot.mk_C, AdjoinRoot.mk_X]

theorem μ_pt (i : Fin 30) :
    μ (W := E) (Multiplicative.ofAdd (pt i)) = (QuotientGroup.mk (ptUnit i) : E.M) := by
  show E.μX (xQ i) = _
  exact μX_of_eval_f_ne_zero (W := E) (eval_f_ne_zero _)

theorem eq_of_prod_μ_eq (I J : Finset (Fin 30))
    (h : ∏ i ∈ I, μ (W := E) (Multiplicative.ofAdd (pt i)) =
      ∏ i ∈ J, μ (W := E) (Multiplicative.ofAdd (pt i))) : I = J := by
  have h1 : (∏ i ∈ I, μ (W := E) (Multiplicative.ofAdd (pt i))) *
      (∏ i ∈ J, μ (W := E) (Multiplicative.ofAdd (pt i))) = 1 := by
    rw [h]
    exact WeierstrassCurve.Affine.M.mul_self _
  simp only [μ_pt] at h1
  rw [← QuotientGroup.mk_prod, ← QuotientGroup.mk_prod, ← QuotientGroup.mk_mul,
    Units.modPow.mk_eq_one_iff_isSquare] at h1
  obtain ⟨S, hSdef⟩ : ∃ S : Multiset (ℤ × ℤ), S = I.val.map xPair + J.val.map xPair := ⟨_, rfl⟩
  have hscale : ∀ i : Fin 30,
      (AdjoinRoot.of E.f (dP i : ℚ)) ^ 2 * ((ptUnit i : Kˣ) : K) =
        AdjoinRoot.of E.f (nP i : ℚ) - AdjoinRoot.of E.f (d2P i : ℚ) * θ := by
    intro i
    have hd : (dP i : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (dP_ne_zero i)
    rw [coe_ptUnit, xQ, d2P, mul_sub, ← map_pow, ← map_mul]
    have hmul : (dP i : ℚ) ^ 2 * ((nP i : ℚ) / (dP i : ℚ) ^ 2) = (nP i : ℚ) := by
      field_simp [hd]
    rw [hmul, Int.cast_mul, ← sq]
  let D : K :=
    (∏ i ∈ I, AdjoinRoot.of E.f (dP i : ℚ)) * (∏ i ∈ J, AdjoinRoot.of E.f (dP i : ℚ))
  have e : D ^ 2 * Units.coeHom K ((∏ i ∈ I, ptUnit i) * ∏ i ∈ J, ptUnit i) =
      (S.map fun x : ℤ × ℤ =>
        AdjoinRoot.of E.f (x.1 : ℚ) - AdjoinRoot.of E.f (x.2 : ℚ) * θ).prod := by
    have hT : ∀ T : Finset (Fin 30),
        (∏ i ∈ T, AdjoinRoot.of E.f (dP i : ℚ)) ^ 2 * (∏ i ∈ T, ((ptUnit i : Kˣ) : K)) =
          (T.val.map fun i =>
            AdjoinRoot.of E.f (nP i : ℚ) - AdjoinRoot.of E.f (d2P i : ℚ) * θ).prod := by
      intro T
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      show (T.val.map fun i =>
        (AdjoinRoot.of E.f (dP i : ℚ)) ^ 2 * ((ptUnit i : Kˣ) : K)).prod = _
      exact congrArg Multiset.prod (Multiset.map_congr rfl fun i _ => hscale i)
    rw [hSdef, Multiset.map_add, Multiset.prod_add, Multiset.map_map, Multiset.map_map,
      map_mul, map_prod, map_prod]
    simp only [Units.coeHom_apply]
    calc D ^ 2 * ((∏ i ∈ I, ((ptUnit i : Kˣ) : K)) * ∏ i ∈ J, ((ptUnit i : Kˣ) : K))
        = ((∏ i ∈ I, AdjoinRoot.of E.f (dP i : ℚ)) ^ 2 * ∏ i ∈ I, ((ptUnit i : Kˣ) : K)) *
          ((∏ i ∈ J, AdjoinRoot.of E.f (dP i : ℚ)) ^ 2 * ∏ i ∈ J, ((ptUnit i : Kˣ) : K)) := by
            dsimp [D]
            ring
      _ = _ := by
            rw [hT I, hT J]
            rfl
  obtain ⟨w, hw⟩ := h1
  have hS : IsSquare ((S.map fun x : ℤ × ℤ =>
      AdjoinRoot.of E.f (x.1 : ℚ) - AdjoinRoot.of E.f (x.2 : ℚ) * θ).prod) :=
    ⟨D * w, by rw [← e]; simp only [Units.coeHom_apply]; rw [hw]; ring⟩
  have hpsi : ∀ i₀ : Fin 30, (S.map (psi (LOf i₀))).prod =
      (if i₀ ∈ I then (-1 : ℤ) else 1) * (if i₀ ∈ J then (-1 : ℤ) else 1) := by
    intro i₀
    have hf : ∀ T : Finset (Fin 30), (T.val.map (psi (LOf i₀) ∘ xPair)).prod =
        if i₀ ∈ T then (-1 : ℤ) else 1 := by
      intro T
      refine Eq.trans ?_ (Finset.prod_ite_eq' T i₀ (fun _ => (-1 : ℤ)))
      show (T.val.map (psi (LOf i₀) ∘ xPair)).prod =
        (T.val.map fun x => if x = i₀ then (-1 : ℤ) else 1).prod
      exact congrArg Multiset.prod (Multiset.map_congr rfl fun i _ => cert i₀ i)
    rw [hSdef, Multiset.map_add, Multiset.prod_add, Multiset.map_map, Multiset.map_map, hf, hf]
  ext i₀
  have key := psi_prod_eq_zero_or_one (LOf i₀) (LOf_good i₀) S hS
  rw [hpsi i₀] at key
  by_cases hI : i₀ ∈ I <;> by_cases hJ : i₀ ∈ J
  · exact iff_of_true hI hJ
  · rw [ite_eq_left hI, ite_eq_right hJ] at key
    norm_num at key
  · rw [ite_eq_right hI, ite_eq_left hJ] at key
    norm_num at key
  · exact iff_of_false hI hJ

noncomputable def rangeElt (I : Finset (Fin 30)) : (μ (W := E)).range :=
  ⟨∏ i ∈ I, μ (W := E) (Multiplicative.ofAdd (pt i)),
    prod_mem fun _ _ => MonoidHom.mem_range.mpr ⟨_, rfl⟩⟩

theorem rangeElt_injective : Function.Injective rangeElt := fun I J h =>
  eq_of_prod_μ_eq I J (congrArg Subtype.val h)

theorem rank_E_ge_30 : 30 ≤ Module.finrank ℤ E.Point := by
  have hcard := card_range_μ (W := E)
  have hempty : IsEmpty {x : ℚ // E.f.eval x = 0} := ⟨fun x => eval_f_ne_zero x.1 x.2⟩
  have h0 : Nat.card {x : ℚ // E.f.eval x = 0} = 0 := Nat.card_eq_zero.mpr (Or.inl hempty)
  have hker : Nat.card (nsmulAddMonoidHom (α := E.Point) 2).ker = 1 := by
    have h2 := card_ker_nsmul_two (W := E)
    rw [h0] at h2
    exact h2
  rw [hker, mul_one] at hcard
  have hfin : Finite (μ (W := E)).range :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  have hle := Nat.card_le_card_of_injective rangeElt rangeElt_injective
  have hfs : Nat.card (Finset (Fin 30)) = 2 ^ 30 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_finset, Fintype.card_fin]
  rw [hfs, hcard] at hle
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp hle

theorem rank_ge_30 : 30 ≤ Module.finrank ℤ curve30.Point := by
  rw [finrank_curve30_eq_finrank_E]
  exact rank_E_ge_30

end Conjectures.MathEncyclopedia.ExactRank30
