import Conjectures.Goldbach.DswStepGammaProgression.FibreSum

noncomputable section
open Finset Equiv GammaDwork GammaProg.RH Function Filter
open scoped Classical Topology
namespace GammaProg.Orbit
open Joint Interior
variable {p b l k d j n D : ℕ} [Fact p.Prime] {x : Bar p}

open Poles GpFruit.Nuclear
variable {r : ℝ}

def valU (x : (FExt p b D)ˣ) : Bar p := (x : FExt p b D).1

lemma valU_ne (x : (FExt p b D)ˣ) : valU x ≠ 0 :=
  fun h => x.ne_zero (Subtype.ext h)

lemma valU_inj : Injective (valU (p:=p) (b:=b) (D:=D)) :=
  fun _ _ h => Units.ext (Subtype.ext h)

lemma valU_mem (x : (FExt p b D)ˣ) : valU x ∈ fieldSet p b D :=
  mem_map.mpr ⟨x.val,mem_univ _,rfl⟩

def holes (p b D : ℕ) [Fact p.Prime] (hr : 1 < r) : Window p (FExt p b D)ˣ :=
  ⟨r,hr,unitLift,fun x => norm_teichLift_eq_one (valU_ne x)⟩

lemma separated (hb : 1 ≤ b) (hD : 1 ≤ D) (hr : 1 < r) :
    (holes p b D hr).Separated := by
  intro x y hxy
  let W := holes p b D hr
  have h (x) : W.z x ^ (p^(b*D)) = W.z x :=
    teichLift_pow_eq_self (Nat.mul_pos hb hD) ((mem_fqSubfield_of_pos hb hD).mp x.val.2)
  refine le_antisymm ((norm_sub_le_max_padicComplex _ _).trans
    (max_le (W.unit x).le (W.unit y).le)) (le_of_not_gt fun ht => hxy ?_)
  exact valU_inj (teichLift_injective (eq_of_pow_eq_self_of_norm_sub_lt_one
    (Nat.mul_pos hb hD) (h x) (h y) ht))

def cycle (hb : 1 ≤ b) (D : ℕ) (hr : 1 < r) (hs : ‖((p^b:ℕ):ℂ_[p])‖ * r ≤ 1) :
    (holes p b D hr).Loop (p^b) where
  big := one_lt_pow₀ (Fact.out : p.Prime).one_lt (Nat.ne_of_gt hb)
  small := hs
  f x := x^(p^b)
  step x := by
    change teichLift p (valU (x^(p^b))) = teichLift p (valU x) ^ (p^b)
    simp [valU,teichLift_pow]

lemma cycled (hb : 1 ≤ b) (hD : 1 ≤ D) (hr : 1 < r) (hs : ‖((p^b:ℕ):ℂ_[p])‖ * r ≤ 1)
    (hd : D ∣ j) (x) : ((cycle hb D hr hs).f^[j]) x = x := by
  have he (i) : valU (((cycle hb D hr hs).f^[i]) x) = (step b)^[i] (valU x) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [iterate_succ_apply',iterate_succ_apply' (step b),← ih]
      simp [cycle,valU,step]
  apply valU_inj
  rw [he]
  exact ((field_period hb hD _).mp (valU_mem x)).trans_dvd hd

lemma choose_holes (p : ℕ) [Fact p.Prime] (hb : 1 ≤ b) (hd : 1 ≤ d)
    {P : Scene p → Prop} (h : Available P) :
    ∃ D, 1 ≤ D ∧ d ∣ D ∧ ∃ r : ℝ, ∃ hr : 1 < r, ‖((p^b:ℕ):ℂ_[p])‖ * r ≤ 1 ∧
      P ⟨_,holes p b D hr⟩ := by
  obtain ⟨t,ht,h⟩ := h
  obtain ⟨k,hk,hf⟩ := Toric.Spin.exists_fixed (fun a : t => (a.val : Bar p)) (b*d)
  have hD := Nat.mul_pos hd hk
  have hn : ‖((p^b:ℕ):ℂ_[p])‖ * (1:ℝ) < 1 := by
    rw [Mahler.norm_q,mul_one]
    apply inv_lt_one_of_one_lt₀
    exact_mod_cast (one_lt_pow₀ (Fact.out : p.Prime).one_lt (Nat.ne_of_gt hb))
  have he : ∀ᶠ r : ℝ in 𝓝 1, ‖((p^b:ℕ):ℂ_[p])‖ * r < 1 :=
    (continuousAt_const.mul continuousAt_id).eventually (gt_mem_nhds hn)
  obtain ⟨r,⟨hp,hs⟩,hr⟩ := ((eventually_nhdsWithin_of_eventually_nhds (s:=Set.Ioi (1:ℝ))
      (h.and he)).and self_mem_nhdsWithin).exists
  refine ⟨d*k,hD,dvd_mul_right _ _,r,hr,hs.le,hp _ rfl ⟨separated hb hD hr,?_⟩⟩
  intro a ha
  have hpa := hf ⟨a,ha⟩
  rw [Nat.mul_assoc] at hpa
  let x : FExt p b (d*k) := ⟨a,(mem_fqSubfield_of_pos hb hD).mpr hpa⟩
  exact ⟨Units.mk0 x (fun h => ht ((show a = 0 from congrArg Subtype.val h) ▸ ha)),rfl⟩

lemma cycle_size (hb : 1 ≤ b) (hD : 1 ≤ D) (hr : 1 < r) (hs : ‖((p^b:ℕ):ℂ_[p])‖ * r ≤ 1)
    (hj : 1 ≤ j) (hd : D ∣ j) : (holes p b D hr).Size ((p^b)^j) := by
  have h := PolesLemmas.size_power (cycle hb D hr hs).size hj
  refine ⟨h.big,h.small,fun x => ?_⟩
  have hx := ((field_period hb hD _).mp (valU_mem x)).trans_dvd hd
  change teichLift p (valU x) ^ ((p^b)^j) = _
  rw [← teichLift_pow,(field_mem hb hj).mp ((field_period hb hj _).mpr hx)]
  rfl

def unitSet (p b j : ℕ) [Fact p.Prime] := (fieldSet p b j).erase 0

lemma unitSum (b j : ℕ) (f : ℂ_[p] → ℂ_[p]) :
    ∑ x : (FExt p b j)ˣ, f (unitLift x) = ∑ a ∈ unitSet p b j, f (teichLift p a) := by
  apply sum_bij (fun x _ => valU x)
  · exact fun x _ => mem_erase.mpr ⟨valU_ne x,valU_mem x⟩
  · exact fun _ _ _ _ h => valU_inj h
  · intro a ha
    obtain ⟨h0,ha⟩ := mem_erase.mp ha
    obtain ⟨x,_,rfl⟩ := mem_map.mp ha
    exact ⟨Units.mk0 x (fun he => h0 (show x.val = 0 by rw [he];rfl)),mem_univ _,rfl⟩
  · exact fun _ _ => rfl

lemma without (hb : 1 ≤ b) (hD : 1 ≤ D) (hj : 1 ≤ j) (hd : D ∣ j)
    (f : ℂ_[p] → ℂ_[p]) :
    (∑ x : (FExt p b j)ˣ, f (unitLift x)) - ∑ y : (FExt p b D)ˣ, f (unitLift y) =
      ∑ x ∈ fieldSet p b j, if active b D x then f (teichLift p x) else 0 := by
  have ht : unitSet p b D ⊆ unitSet p b j := by
    intro a ha
    have hu := mem_erase.mp ha
    exact mem_erase.mpr ⟨hu.1,(field_period hb hj _).mpr
      (((field_period hb hD _).mp hu.2).trans_dvd hd)⟩
  rw [unitSum,unitSum,← sum_sdiff_eq_sub ht,← sum_filter]
  congr 1
  ext x
  rw [Finset.mem_filter,Finset.mem_sdiff,unitSet,unitSet,Finset.mem_erase,Finset.mem_erase,field_mem hb hD,active]
  tauto

open Interior.Frame
variable {I A : Type} {w : I → PosReal} [Fintype A] {F : Frame p w} {X : Family p w A}

lemma full_raw (hb : 1 ≤ b) (hD : 1 ≤ D) (hr : 1 < r) (hs : ‖((p^b:ℕ):ℂ_[p])‖ * r ≤ 1)
    (hj : 1 ≤ j) (hd : D ∣ j) (m : F.Morph (p^b) X.atPoint) (h : X.Covariant (p^b) F.Y)
    (hl : l.Prime) (hdv : l ∣ p^b-1) (a : TwistSet l) :
    (collection (cycle hb D hr hs) m h hl hdv a).raw j =
      ∑ x ∈ fieldSet p b j, if active b D x then
        Interior.signed F (X.twist (idx (p^b) l a)) (p^b) j (teichLift p x) else 0 := by
  have orth (i : ℕ) := sum_unitLift (p:=p) hb hj i
  simp only [pow_mul,Nat.cast_sub (show 1 ≤ (p^b)^j by
    exact Nat.one_le_pow _ _ (pow_pos (Fact.out : p.Prime).pos b)),Nat.cast_one] at orth
  rw [collection,raw_trace (cycle hb D hr hs) _ _ hj (cycled hb hD hr hs hd) (cycle_size hb hD hr hs hj hd) _ orth]
  exact without hb hD hj hd _

variable (Y : ℕ → Bar p → ℤ)
def Realized (F : Frame p w) (X : Family p w A) (b D : ℕ) :=
  ∀ j, 1 ≤ j → D ∣ j → ∀ x ∈ fieldSet p b j, active b D x →
    Interior.signed F X (p^b) j (teichLift p x) = (Y j x:ℂ_[p])

lemma sum_raw (hb : 1 ≤ b) (hD : 1 ≤ D) (hr : 1 < r) (hs : ‖((p^b:ℕ):ℂ_[p])‖ * r ≤ 1)
    (m : F.Morph (p^b) X.atPoint) (h : X.Covariant (p^b) F.Y)
    (hl : l.Prime) (hdv : l ∣ p^b-1) (hy : Realized Y F X b D) (j : ℕ) (hj : 1 ≤ j) :
    Wheel.sumRaw (collection (cycle hb D hr hs) m h hl hdv) D j = (selected Y b D l j:ℂ_[p]) := by
  rw [Wheel.sumRaw,selected]
  split
  · rename_i hd
    rw [Int.cast_mul,Int.cast_natCast,sampledTotal,Int.cast_sum]
    congr 1
    simp_rw [full_raw hb hD hr hs hj hd]
    rw [sum_comm]
    refine sum_congr rfl fun x hx => ?_
    rw [locals]
    by_cases ha : active b D x
    · simp only [ite_eq_left ha]
      have he := fixed_period (one_lt_pow₀ (one_lt_pow₀ (Fact.out : p.Prime).one_lt
        (Nat.ne_of_gt hb)) (Nat.ne_of_gt hj)) ((field_mem hb hj).mp hx) ha.1
      have ht : teichLift p x ^ ((p^b)^j-1) = 1 := by rw [← teichLift_pow,he,teichLift_one]
      change amp F X (p^b) l j (teichLift p x) = _
      rw [amp_eval _ _ (cycle hb D hr hs).big hl hdv ht,hy j hj hd x hx ha]
      rw [← teichLift_pow,show (teichLift p (x ^ (((p^b)^j-1)/l)) = 1) = _ from propext (by rw [← teichLift_one (p:=p),teichLift_injective.eq_iff]),
        Int.cast_mul,filterWeight,Int.cast_sub,Int.cast_one]
      simp [apply_ite (Int.cast (R:=ℂ_[p]))]
    simp [ha]
  simp

variable {z : ℂ_[p]} {φ : Dual p w} {S : ℝ} {s : ℕ}

def Controlled (F : Frame p w) (X : Family p w A) (b s : ℕ) (S : ℝ) : Prop :=
  ∃ d, 1 ≤ d ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ D, 1 ≤ D → d ∣ D →
    Tested Y b D ∧ Realized Y F X b D ∧
    ∀ j, 1 ≤ j → D ∣ j → ∀ x ∈ fieldSet p b j, active b D x → |(Y j x:ℝ)| ≤ M*(S^s)^j

theorem at_prime (hb : 1 ≤ b) (m : F.Morph (p^b) X.atPoint) (h : X.Covariant (p^b) F.Y)
    (hl : l.Prime) (hdv : l ∣ p^b-1) (hsafe : F.Safe l) (seed : F.Prepared)
    (ht : F.TestAt φ) (he : X.Eigen φ z) (hz : z ≠ 0) (hs : 1 ≤ S) (hq : (p:ℝ)^b = S^2)
    (hc : Controlled Y F X b s S) (ι : ℂ_[p] ≃+* ℂ) : ‖ι z‖ ≤ S^(s+2) := by
  obtain ⟨d,hd,M,hm,hc⟩ := hc
  obtain ⟨D,hD,hdd,r,hr,hr',hp⟩ := choose_holes p hb hd (seed.approve X (p^b) l z)
  obtain ⟨htest,hrz,hg⟩ := hc D hD hdd
  let L := cycle hb D hr hr'
  let _ : Nonempty (TwistSet l) := ⟨⟨1,mem_Ico.mpr ⟨le_rfl,hl.one_lt⟩⟩⟩
  have hi : Injective L.f := by
    intro x y hxy
    apply valU_inj
    apply step_inj b
    have he : ∀ x, step b (valU x) = valU (L.f x) := by
      intro x
      simp [L,cycle,step,valU]
    rw [he,he,hxy]
  have hone : (holes p b D hr).z 1 = 1 := by
    change teichLift p (valU (1 : (FExt p b D)ˣ)) = 1
    simp [valU]
  have hsep := separated (p:=p) hb hD hr
  exact Wheel.pole (collection L m h hl hdv) hD
    (Nat.cast_ne_zero.mpr (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)) hz
    (collection_test L m h hl hdv hsep hp hz hsafe)
    (collection_hit L m h hl hdv hsep hi hone hb ht he hz)
    (sum_raw Y hb hD hr hr' m h hl hdv hrz) ι (integral_selected Y hb hl hdv htest) hs
    (selected_growth Y hb hm hs hq hg)

lemma Controlled.up {C : Type} [Fintype C] {Z : Family p w C}
    (hc : Controlled Y F X b s S) (hb : 1 ≤ b) (hk : 1 ≤ k)
    (h : ∀ x, Z.atPoint x = X.sampled (p^b) x k) :
    Controlled (fun j => Y (k*j)) F Z (b*k) s (S^k) := by
  obtain ⟨d,hd,M,hm,hc⟩ := hc
  refine ⟨d,hd,M,hm,fun D hD hdd => ?_⟩
  obtain ⟨ht,hr,hg⟩ := hc (k*D) (Nat.mul_pos hk hD) (dvd_mul_of_dvd_right hdd k)
  have he (x : Bar p) : active (b*k) D x → active b (k*D) x := by
    rw [active,active,pow_mul p,← pow_mul];exact id
  have hf (j) (hj : 1 ≤ j) {x : Bar p} (hx : x ∈ fieldSet p (b*k) j) :
      x ∈ fieldSet p b (k*j) := by
    rw [field_mem (Nat.mul_pos hb hk) hj,pow_mul p,← pow_mul] at hx
    exact (field_mem hb (Nat.mul_pos hk hj)).mpr hx
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro j hj x hx ha i
    have hh := ht.invariant _ (Nat.mul_pos hk hj) _ (hf j hj hx) (he x ha) (k*i)
    rw [step_iter,pow_mul (p^b)] at hh
    rw [step_iter,pow_mul p];exact hh
  · intro j hj x hx ha
    exact (ht.integral _ (Nat.mul_pos hk hj) _ (hf j hj hx) (he x ha)).congr
      (fun i _ => by rw [Nat.mul_assoc])
  · intro j hj hd x hx ha
    rw [Interior.signed,pow_mul,sample_power h]
    exact hr _ (Nat.mul_pos hk hj) (Nat.mul_dvd_mul_left _ hd) _ (hf j hj hx) (he x ha)
  · intro j hj hd x hx ha
    rw [← pow_mul S k s,Nat.mul_comm k s,pow_mul S s k,← pow_mul (S^s) k j]
    exact hg _ (Nat.mul_pos hk hj) (Nat.mul_dvd_mul_left _ hd) _ (hf j hj hx) (he x ha)

lemma Controlled.tensor {J C : Type} [Fintype C] {v : J → PosReal} {E : Frame p v}
    {Z : Family p v C} (hc : Controlled Y F X b s S)
    (h : ∀ (x : ℂ_[p]) (n : ℕ), 0 < n →
        Interior.signed E Z (p^b) n x = Interior.signed F X (p^b) n x ^ k) :
    Controlled (fun j x => Y j x ^ k) E Z b (s*k) S := by
  obtain ⟨d,hd,M,hm,hc⟩ := hc
  refine ⟨d,hd,M^k,pow_nonneg hm _,fun D hD hdd => ?_⟩
  obtain ⟨ht,hr,hg⟩ := hc D hD hdd
  refine ⟨⟨fun j hj x hx ha i => congrArg (fun a : ℤ => a^k) (ht.invariant j hj x hx ha i),
    fun j hj x hx ha => (ht.integral j hj x hx ha).raise k⟩,?_,?_⟩
  · intro j hj hd x hx ha
    rw [h _ _ hj,hr j hj hd x hx ha,Int.cast_pow]
  · intro j hj hd x hx ha
    have hh := pow_le_pow_left₀ (abs_nonneg _) (hg j hj hd x hx ha) k
    rw [mul_pow,← pow_mul,Nat.mul_comm j k,pow_mul] at hh
    rw [Int.cast_pow,abs_pow,pow_mul];exact hh

theorem amplify (hb : 1 ≤ b) (m : F.Morph (p^b) X.atPoint) (h : X.Covariant (p^b) F.Y)
    (seed : F.Prepared) (ht : F.TestAt φ) (he : X.Eigen φ z) (hz : z ≠ 0)
    (hs : 1 ≤ S) (hq : (p:ℝ)^b = S^2) (hc : Controlled Y F X b s S)
    (ι : ℂ_[p] ≃+* ℂ) : ‖ι z‖ ≤ S^s := by
  have hs' : 0 < S := zero_lt_one.trans_le hs
  have hh (n : ℕ) (hn : 1 ≤ n) : ‖ι z‖ ^ n ≤ S^(s*n+2) := by
    obtain ⟨J,v,C,hC,E,Z,θ,hsd,hm,hk,hf,hz',hr⟩ := Frame.tensor seed m h ht he hn
    obtain ⟨l,hl,hp,hsa⟩ := hsd.prime
    obtain ⟨k,hk',hd⟩ := Frame.multiple b hb hl hp
    obtain ⟨A,hA,T,hm',hg,ha,hp'⟩ := Frame.enlarge hm hk hz' hk'
    rw [← pow_mul] at hm' hg
    have hc' := Controlled.up _ (Controlled.tensor Y hc hr) hb hk' hp'
    have hq' : (p:ℝ)^(b*k) = (S^k)^2 := by
      rw [pow_mul,hq,← pow_mul,Nat.mul_comm 2 k,pow_mul]
    have hres := at_prime _ (Nat.mul_pos hb hk') hm' hg hp hd hsa hsd hf ha
      (pow_ne_zero _ (pow_ne_zero _ hz)) (one_le_pow₀ hs) hq' hc' ι
    rw [map_pow,map_pow,norm_pow,norm_pow,← pow_mul S k,Nat.mul_comm k,pow_mul] at hres
    exact le_of_pow_le_pow_left₀ (Nat.ne_of_gt hk') (by positivity) hres
  by_contra! hbad
  have hw := (one_lt_div (show 0 < S^s by positivity)).mpr hbad
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (S^2) hw
  have hv := hk.trans_le (pow_le_pow_right₀ hw.le (Nat.le_succ k))
  rw [div_pow,lt_div_iff₀ (by positivity),← pow_mul,mul_comm,← pow_add] at hv
  exact hv.not_ge (hh (k+1) (Nat.succ_pos _))
