import Mathlib

import Conjectures.Goldbach.Zsigmondy1892PrimitivePrimeDivisor

namespace FermatLift

open Nat Finset

def good (k : ℕ) : Prop :=
  1 < k ∧ 2 ^ (k-1) % k = 1 ∧ ∀ p : ℕ, p.Prime → p ∣ k → ¬ (p-1 ∣ k-1)

lemma mod_pow {x n d a b : ℕ} (h : x ^ d ≡ 1 [MOD n]) (hab : a ≡ b [MOD d]) :
    x ^ a ≡ x ^ b [MOD n] := by
  have aux (k : ℕ) : x ^ k ≡ x ^ (k % d) [MOD n] := by
    calc
      x ^ k = x ^ (k % d + d * (k / d)) := by rw [Nat.mod_add_div]
      _ = x ^ (k % d) * (x ^ d) ^ (k / d) := by rw [pow_add, pow_mul]
      _ ≡ x ^ (k % d) * 1 ^ (k / d) [MOD n] :=
        (Nat.ModEq.refl _).mul (h.pow _)
      _ = _ := by simp
  have he : a % d = b % d := hab
  exact (aux a).trans (he.symm ▸ (aux b).symm)

lemma dvdPow {x d k n : ℕ} (h : x ^ d ≡ 1 [MOD n]) (hdk : d ∣ k) :
    x ^ k ≡ 1 [MOD n] := by
  obtain ⟨j,rfl⟩ := hdk
  rw [pow_mul]
  simpa using h.pow j

lemma fromMod {n : ℕ} (hn : 1 < n) (h : 2^(n-1) ≡ 1 [MOD n]) :
    2^(n-1) % n = 1 :=
  (show 2^(n-1) % n = 1 % n from h).trans (Nat.mod_eq_of_lt hn)

/- A composite Fermat number works on its own. No prime factor can
have predecessor a power of two, by pairwise coprimality. -/
lemma composite {j : ℕ} (hj : ¬ (fermatNumber j).Prime) : good (fermatNumber j) := by
  have hg := Nat.two_lt_fermatNumber j
  have he : fermatNumber j - 1 = 2^(2^j) := by simp [Nat.fermatNumber]
  have he' : 2^(2^(j+1)) ≡ 1 [MOD fermatNumber j] := by
    rw [Nat.ModEq, ← ZMod.natCast_eq_natCast_iff', Nat.cast_pow, Nat.cast_ofNat]
    have hb : (2:ZMod (fermatNumber j))^(2^j) + 1 = 0 := by
      have h0 : ((2^(2^j)+1:ℕ) : ZMod (fermatNumber j)) = 0 := ZMod.natCast_self _
      push_cast at h0
      exact h0
    rw [pow_succ, pow_mul, eq_neg_of_add_eq_zero_left hb]
    simp
  refine ⟨by omega, fromMod (by omega) (dvdPow he' ?_), ?_⟩
  · rw [he]
    exact Nat.pow_dvd_pow _ (Nat.lt_two_pow_self (n:=j))
  · intro p hp hd hp'
    rw [he] at hp'
    obtain ⟨m,_,hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hp'
    have hu : p = 2^m + 1 := by have := hp.two_le; omega
    have hne : m ≠ 0 := by
      rintro rfl
      simp only [pow_zero, Nat.reduceAdd] at hu
      exact (Nat.not_even_iff_odd.mpr (Nat.odd_fermatNumber j))
        (even_iff_two_dvd.mpr (hu ▸ hd))
    obtain ⟨a,ha⟩ := Nat.pow_of_pow_add_prime (a:=2) (by decide) hne (hu ▸ hp)
    rw [ha] at hu
    change p = fermatNumber a at hu
    by_cases hh : a = j
    · subst a
      exact hj (hu ▸ hp)
    · exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt (dvd_of_eq hu) hd
        (Nat.coprime_fermatNumber_fermatNumber hh)

/- A covering congruence certificate for the Sierpiński number 271129. -/
lemma cover (s : ℕ) : ¬ Nat.Prime (2^s * 271129 + 1) := by
  have all : ∀ i : Fin 24, ∃ m ∈ range 242, 1 < m ∧
      (2^24 : ℕ) % m = 1 % m ∧ m ∣ 2^i.val * 271129 + 1 := by decide +kernel
  obtain ⟨m,hm,h1,h2,h3⟩ := all ⟨s % 24,Nat.mod_lt _ (by decide)⟩
  have eq := mod_pow (show 2 ^ 24 ≡ 1 [MOD m] from h2)
    (show s ≡ s % 24 [MOD 24] by unfold Nat.ModEq; simp)
  have h4 : m ∣ 2^s * 271129 + 1 :=
    ((eq.mul_right 271129 |>.add_right 1).dvd_iff (dvd_refl m)).mpr h3
  intro hp
  have := (hp.dvd_iff_eq (by omega : m ≠ 1)).mp h4
  have h5 : 0 < 2^s := by positivity
  have := mem_range.mp hm
  omega

lemma repeat_two {t : ℕ} (ht : 780 ∣ t) :
    2^(2^t) ≡ 2 [MOD 271129] := by
  have h0 : (2:ℕ)^780 ≡ 1 [MOD 33891] := by decide +kernel
  have h1 : (2:ℕ)^33891 ≡ 1 [MOD 271129] := by decide +kernel
  simpa only [pow_one] using mod_pow h1 (dvdPow h0 ht)

end FermatLift

/- A polynomial certificate for the residue calculation. The four identities
are equalities between products of Fermat factors with repeated exponents.
An integer linear combination removes the variable except for a common x. -/
namespace FermatLift
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
lemma certificate {R : Type} [CommRing R] (x : R)
    (h0 : (x ^ 2 + 1) ^ 5 * (x ^ 4 + 1) ^ 6 = (x + 1) ^ 17 * (x ^ 8 + 1) ^ 2)
    (h1 : (x ^ 4 + 1) ^ 6 * (x ^ 8 + 1) ^ 2 = (x + 1) ^ 5 * (x ^ 2 + 1) * (x ^ 16 + 1))
    (h2 : (x + 1) ^ 12 * (x ^ 8 + 1) ^ 4 = (x ^ 2 + 1) ^ 6 * (x ^ 16 + 1))
    (h3 : (x ^ 16 + 1) ^ 3 = (x + 1) ^ 14 * (x ^ 2 + 1) * (x ^ 4 + 1) ^ 5)
    : (4338064 : R) * x = 0 := by
  linear_combination
    (13130506572038142385401215219238064322428202772684904999178744365145456393675738721589 + x * (-8048692117165390339740860068337948163330438828873355664627765865479495092159515255987 + x * (4739180049592010785401248540162929025081837189548181248900642520306660117630080942034 + x * (-2590704403241269584140320842167137307921855642232505163574124528536554387464980336706 + x * (1354430849610601500941619599555823779862799196530062652407537098640649040346721359629 + x * (-618442043005733493204411224844969697221223570546449466309890361209134099327032509579 + x * (286042004195378071051599642906887759129542929193198508202197757458996812792627278306 + x * (-121769828761876501035029011258801257588049798139529651775152595632178419905825195001 + x * (26258123966649188131626286188468642385278451696515981103043192600266649862143303141617 + x * (-16023114220019968832928075731361953904678081665466281875725671898087288457737136652207 + x * (9396192874441743782846972602921260395391769212737511669742728461761089900916098880216 + x * (-5253886386989145506543226150245258540284799678028966155409383367713034622740260147634 + x * (2773491824639486113253814098209789107593260127743971776336405370668637366781824772427 + x * (-1282864928782536896635510339082679232413326660121844436732899428975220541617320894581 + x * (488111815972162847800230871393149484368290457364007052491360740862204142446453478358 + x * (-179898864351038107611609579530632994959954050145440354743699205828983175784014897450 + x * (13171168026543471416761949842100608659150152037165421707475968979006891644049587773476 + x * (-8003938892536483459308538346371439657066253839277464117115392011365049929586148880596 + x * (4641846276901132059912603550844141573089756911526790544093898485852860658000722725356 + x * (-2607646996220424798218667680705821452807572878637322933008675060453231967036732880282 + x * (1416510154851483285752984486473861572329391216094314226111457473751485883229184043044 + x * (-679131489003721367983282727048899824472962544648488326113184820920298558357069447856 + x * (241855884549202169867948924195935201382222499112189818395135868492008204995320019440 + x * -44804193547898250099599511977247656756157708191131068429540836537343147392910742745))))))))))))))))))))))) * h0 +
    (-13168881772112464092220430288033376677428719305766492787827669524618000539944159110103 + x * (7537020775087748111861394761016819369376891048426352307351286071706638654683507476451 + x * (-72363741985761936366580658312720943372659958078902261134278179029774911568310045789351 + x * (37776575848954178498761207089699004153802783319903069817537390538843298799618383096570 + x * (-164684792764185983834942721028674378045621667538104922327551466298560643591201902516161 + x * (84837072303304149196749694088274637458607507474715182619268924321578675956771483725970 + x * (-191390487285507612113042773984762265330367190053242595853620034080341048943812458503569 + x * (110328101510906729131282312844417782736610158879578272257573821275387461227372285883718 + x * (-121628421702406110998976415726633381485786727174798698587923518579527538590699348804592 + x * (81424169572694567155032739999876673170401382955937810009685084939172681839450797663591 + x * (-45567752526751749844607869505995450968293781368483097685192041290862560874665828958356 + x * (34700075031344261094366269194766500865782715973590376274886089876124850125239703421096 + x * (-8216862307048449668041818720186391860423459747232513785413732717504933393784719578668 + x * (11442211013007628434635082530764306567439317035090059424138029065710434148123116203804 + x * (495395075586875420160536853669137649994329562070276579930011189178203377731504210288 + x * (2125086281335209467216321664950362629349360041741232671455461297669265397807666702584 + x * (60959963011875605411278907450815756756366963303862489961262820560678971016054753000 + x * 92589962764836774459389626770853493588631203093463852676964311538524426587763168168))))))))))))))))) * h1 +
    (13041589792435063771790863621054126776183152772353106733951956837647172405184352410879 + x * (57333619425680836532333470822649353262952670092127416314930484584474416637672240827304 + x * (95505117748118247405122703564441070079644838402221655609032354937115584884580479191787 + x * (71660235719314922007627701355262329440656028531100971629858651455277489729561215022385 + x * (20591869317823779031237986699714921390382743501167348353139144798957769820049293504817 + x * (0 + x * (0 + x * (0 + x * (0 + x * (0 + x * (0 + x * (0 + x * (0 + x * -26273688619864063424169209164873480380018527146545049161070800690198337419129879056))))))))))))) * h2 +
    (-62508953918952487802010273873620627138429809898117159962630323758334795039609866001 + x * (10974649102202951170828509732477326179364567697594933460689810689399054852167278927 + x * (-45721769847064103996153743318525626905717745144870445538523795963027599478021770236 + x * (43212436144855841752079162803018965305412736694677873925551265899643333657698002252 + x * (4936693172076347965497821798844132732784113848359218119036154145834162555488450554 + x * (24720143150371017651575425570573692493021883185519904815508743984997475271467930122 + x * (-1924930995722095709724589474192265443385675220715802395000679180923172601205088908 + x * (-7685781446036744565116352550849779486844704602154103470957801151986133507634130532 + x * (-32335777670607264288796833645516850334524844848642786853089917307650274374726966513 + x * -21512080597074460935620905628732356452454967755787735086352674310982941775722546367))))))))) * h3

end FermatLift

namespace FermatLift
open Nat Finset

def value (r : ℕ) (S : Finset ℕ) : ZMod r :=
  ∏ i ∈ S, (fermatNumber i : ZMod r)

lemma value_mul {A B : Finset ℕ} (r : ℕ) (h : Disjoint A B) :
    value r (A ∪ B) = value r A * value r B := by
  exact Finset.prod_union h

lemma value_one (i r : ℕ) : value r {i} = (2:ZMod r) ^ (2^i) + 1 := by
  unfold value
  rw [Finset.prod_singleton, Nat.fermatNumber]
  push_cast
  rfl

lemma period {n : ℕ} (h : 780 ∣ n) (i : ℕ) :
    (fermatNumber (i+n) : ZMod 271129) = (fermatNumber i : ZMod 271129) := by
  apply (ZMod.natCast_eq_natCast_iff ..).mpr
  unfold Nat.fermatNumber
  rw [add_comm i, pow_add, pow_mul]
  exact ((repeat_two h).pow (2^i)).add_right 1

/- Shift a fixed set of positions into successive 24-period blocks.
The shifted products agree modulo 271129, even if they are different
modulo r. Using disjoint blocks keeps every factor squarefree. -/
lemma copies {t : ℕ} {S : Finset ℕ} (hS : S ⊆ Ico t (t+18720)) (n : ℕ) :
    ∃ U ⊆ Ico (t+18720) (t+18720*(n+1)),
      value 271129 U = value 271129 S ^ n := by
  induction n with
  | zero => exact ⟨∅, empty_subset _, by simp [value]⟩
  | succ n ih =>
    obtain ⟨U,hU,hu⟩ := ih
    let a := 18720 * (n+1)
    let V := S.image (· + a)
    have hv : value 271129 V = value 271129 S := by
      unfold value V
      rw [prod_image (by exact fun i _ j _ h => Nat.add_right_cancel h)]
      exact prod_congr rfl fun i _ => period (by unfold a; exact ⟨24 * (n+1),by ring⟩) i
    have bound : ∀ z ∈ V, t + 18720*(n+1) ≤ z ∧ z < t+18720*(n+1+1) := by
      intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      have := mem_Ico.mp (hS hi)
      unfold a
      omega
    have ds : Disjoint U V := disjoint_left.mpr fun z u v =>
      not_lt_of_ge (bound z v).1 (mem_Ico.mp (hU u)).2
    refine ⟨U ∪ V,?_,?_⟩
    · rw [Nat.mul_succ 18720 (n+1)]
      intro z hz
      rcases mem_union.mp hz with ha|ha
      · have := mem_Ico.mp (hU ha)
        exact mem_Ico.mpr ⟨this.1,this.2.trans_le (Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩
      · have := bound z ha
        rw [Nat.mul_succ 18720 (n+1)] at this
        exact mem_Ico.mpr ⟨le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (Nat.succ_pos n)) _) this.1,this.2⟩
    · rw [value_mul _ ds,hu,hv,pow_succ]

/- Under the putative obstruction, every product equal to 1 modulo
271129 is also 1 modulo r. Append the same inverse to two equal
products in the first block. This transports arbitrary nonzero
multiplicative identities without any primality assumption on r. -/
def Lifts (t r : ℕ) : Prop :=
  ∀ S ⊆ Ico t (t+5075516160), value 271129 S = 1 → value r S = 1

lemma transfer {t r : ℕ} (hl : Lifts t r)
    {S T : Finset ℕ} (hS : S ⊆ Ico t (t+18720)) (hT : T ⊆ Ico t (t+18720))
    (he : value 271129 S = value 271129 T) (hn : value 271129 S ≠ 0) :
    value r S = value r T := by
  have : Fact (Nat.Prime 271129) := ⟨by norm_num⟩
  obtain ⟨U,hU,hu⟩ := copies hS 271127
  have eq : value 271129 S * value 271129 U = 1 := by
    rw [hu, mul_comm, ← pow_succ]
    exact ZMod.pow_card_sub_one_eq_one hn
  have combine (A : Finset ℕ) (ha : A ⊆ Ico t (t+18720))
      (heq : value 271129 A = value 271129 S) :
      value r A * value r U = 1 := by
    have ds : Disjoint A U := disjoint_left.mpr fun x hx u =>
      not_lt_of_ge (mem_Ico.mp (hU u)).1 (mem_Ico.mp (ha hx)).2
    rw [← value_mul _ ds]
    apply hl
    · intro z hz
      rcases mem_union.mp hz with a|a
      · have := mem_Ico.mp (ha a)
        exact mem_Ico.mpr (by omega)
      · have := mem_Ico.mp (hU a)
        exact mem_Ico.mpr (by omega)
    · rw [value_mul _ ds,heq,eq]
  have a := combine S hS rfl
  have b := combine T hT he.symm
  calc
    value r S = value r S * (value r T * value r U) := by rw [b,mul_one]
    _ = value r T * (value r S * value r U) := by ring
    _ = _ := by rw [a,mul_one]

/- A product using k of the first 24 periods can begin at any
available period boundary. This convention also permits powers. -/
def Makes (t r k : ℕ) (u : ZMod 271129) (v : ZMod r) : Prop :=
  ∀ b : ℕ, b + k ≤ 24 →
    ∃ S ⊆ Ico (t + 780*b) (t + 780*(b+k)), value 271129 S = u ∧ value r S = v

variable {t r k j : ℕ} {u u' : ZMod 271129} {v v' : ZMod r}

lemma Makes.mul (hu : Makes t r k u v) (hv : Makes t r j u' v') :
    Makes t r (k+j) (u*u') (v*v') := by
  intro b hb
  obtain ⟨S,hS,hs,hx⟩ := hu b (by omega)
  obtain ⟨T,hT,ht,hy⟩ := hv (b+k) (by omega)
  have ds : Disjoint S T := disjoint_left.mpr fun x h w =>
    not_lt_of_ge (mem_Ico.mp (hT w)).1 (mem_Ico.mp (hS h)).2
  refine ⟨S ∪ T,?_,by rw [value_mul _ ds,hs,ht],by rw [value_mul _ ds,hx,hy]⟩
  intro z hz
  rcases mem_union.mp hz with a|a
  · have := mem_Ico.mp (hS a)
    exact mem_Ico.mpr (by omega)
  · have := mem_Ico.mp (hT a)
    exact mem_Ico.mpr (by omega)

lemma Makes.pow (hu : Makes t r k u v) (n : ℕ) :
    Makes t r (k*n) (u^n) (v^n) := by
  induction n with
  | zero =>
    intro b _
    exact ⟨∅,empty_subset _,by simp [value],by simp [value]⟩
  | succ n ih =>
    rw [pow_succ,pow_succ,Nat.mul_succ]
    exact ih.mul hu

lemma Makes.take (hu : Makes t r k u v) (hk : k ≤ 24) :
    ∃ S ⊆ Ico t (t+18720), value 271129 S = u ∧ value r S = v := by
  obtain ⟨S,hS,hs,hv⟩ := hu 0 (by omega)
  refine ⟨S,?_,hs,hv⟩
  intro x a
  have := mem_Ico.mp (hS a)
  exact mem_Ico.mpr (by omega)

lemma Makes.compare (hl : Lifts t r)
    (h : Makes t r k u v) (h' : Makes t r j u' v')
    (a : k ≤ 24) (b : j ≤ 24) (he : u = u') (hne : u ≠ 0) : v = v' := by
  obtain ⟨S,hS,hs,rfl⟩ := h.take a
  obtain ⟨T,hT,ht,rfl⟩ := h'.take b
  exact transfer hl hS hT (by rw [hs,ht,he]) (by rwa [hs])

lemma atomic (hl : Lifts t r) (ht : 780 ∣ t) (i : ℕ) (hi : i < 5)
    (nz : (2 : ZMod 271129)^(2^i) + 1 ≠ 0) :
    Makes t r 1 ((2:ZMod 271129)^(2^i) + 1)
      (((2:ZMod r)^(2^t))^(2^i) + 1) := by
  have first : value 271129 {t+i} = (2:ZMod 271129)^(2^i) + 1 := by
    unfold value
    rw [prod_singleton,add_comm t,period ht]
    simpa only [value,prod_singleton] using value_one i 271129
  intro b hb
  have same : value 271129 {t + 780*b+i} = value 271129 {t+i} := by
    unfold value
    rw [prod_singleton,prod_singleton,show t+780*b+i=t+i+780*b by omega]
    exact period (dvd_mul_right _ _) _
  refine ⟨{t+780*b+i},singleton_subset_iff.mpr (mem_Ico.mpr (by omega)),same.trans first,?_⟩
  have he := transfer hl (S:={t+780*b+i}) (T:={t+i})
    (singleton_subset_iff.mpr (mem_Ico.mpr (by omega)))
    (singleton_subset_iff.mpr (mem_Ico.mpr (by omega))) same (by rwa [same,first])
  rw [he,value_one,pow_add,pow_mul]
end FermatLift

namespace FermatLift
open Nat Finset

/- The first five Fermat factors satisfy four short, independent
multiplicative relations modulo 271129. Transport the relations and
then use the integer certificate. -/
set_option maxHeartbeats 1500000 in
lemma obstruction {t r : ℕ} (hl : Lifts t r) (ht : 780 ∣ t) (odd : Odd r) :
    r ∣ 271129 := by
  let x := (2 : ZMod r) ^ (2^t)
  have a : Makes t r 1 ((2:ZMod 271129)+1) (x+1) := by
    simpa only [pow_zero,pow_one] using atomic hl ht 0 (by decide) (by decide +kernel)
  have b : Makes t r 1 ((2:ZMod 271129)^2+1) (x^2+1) :=
    atomic hl ht 1 (by decide) (by decide +kernel)
  have c : Makes t r 1 ((2:ZMod 271129)^4+1) (x^4+1) :=
    atomic hl ht 2 (by decide) (by decide +kernel)
  have d : Makes t r 1 ((2:ZMod 271129)^8+1) (x^8+1) :=
    atomic hl ht 3 (by decide) (by decide +kernel)
  have e : Makes t r 1 ((2:ZMod 271129)^16+1) (x^16+1) :=
    atomic hl ht 4 (by decide) (by decide +kernel)
  have cert : (4338064 : ZMod r) * x = 0 := by
    apply certificate
    · exact Makes.compare hl ((b.pow 5).mul (c.pow 6)) ((a.pow 17).mul (d.pow 2))
        (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    · exact Makes.compare hl ((c.pow 6).mul (d.pow 2)) (((a.pow 5).mul b).mul e)
        (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    · exact Makes.compare hl ((a.pow 12).mul (d.pow 4)) ((b.pow 6).mul e)
        (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    · exact Makes.compare hl (e.pow 3) (((a.pow 14).mul b).mul (c.pow 5))
        (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have div : r ∣ 4338064 * 2^(2^t) := by
    apply (ZMod.natCast_eq_zero_iff ..).mp
    push_cast
    exact cert
  have cop := Nat.coprime_two_right.mpr odd
  have h : r ∣ 2^4 * 271129 := (cop.pow_right (2^t)).dvd_of_dvd_mul_right div
  exact (cop.pow_right 4).dvd_of_dvd_mul_left h

end FermatLift

namespace FermatLift
open Nat Finset

/- Pick a prime at which 2 has exact order 271129 * 2^M.
The odd part of its predecessor has to be a strict multiple of
271129, by the covering congruences. -/
lemma choose_prime (M : ℕ) :
    ∃ q s r : ℕ, Nat.Prime q ∧ M < q ∧ M ≤ s ∧
      q-1 = 2^s * r ∧ Odd r ∧ 271129 ∣ r ∧ r ≠ 271129 ∧
      2^(271129*2^M) ≡ 1 [MOD q] := by
  let n := 271129 * 2^M
  have hM : M < 2^M := Nat.lt_two_pow_self
  have hn : 6 < n := by unfold n; omega
  obtain ⟨q,hq,hd,hprim⟩ := Conjectures.Goldbach.Zsigmondy1892PrimitivePrimeDivisor
    2 1 n (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  simp only [one_pow] at hd hprim
  have h1 : 2^n ≡ 1 [MOD q] :=
    ((Nat.modEq_iff_dvd' (Nat.one_le_pow n 2 (by decide))).mpr hd).symm
  have co : Nat.Coprime 2 q := by
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    intro hd2
    have ha : 2 ∣ 2^n := dvd_pow_self _ (by omega : n ≠ 0)
    exact absurd ((h1.dvd_iff hd2).mp ha) (by decide)
  have hf := Nat.ModEq.pow_card_sub_one_eq_one hq co
  have hdq : n ∣ q-1 := by
    apply Nat.dvd_of_mod_eq_zero
    by_contra he
    apply hprim ((q-1) % n) (by omega) (Nat.mod_lt _ (by omega))
    apply (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide : 0 < 2))).mp
    exact hf.symm.trans (mod_pow h1 (by unfold Nat.ModEq; simp))
  have hqt := hq.two_le
  have hnq := Nat.le_of_dvd (by omega : 0 < q-1) hdq
  let s := (q-1).factorization 2
  let r := (q-1) / 2^s
  have eq : q-1 = 2^s*r := (Nat.ordProj_mul_ordCompl_eq_self (q-1) 2).symm
  have nd : ¬ 2 ∣ r := Nat.not_dvd_ordCompl Nat.prime_two (by omega : q-1 ≠ 0)
  have hl : M ≤ s := by
    by_contra! hh
    have ht : 2^(s+1) ∣ q-1 :=
      (Nat.pow_dvd_pow 2 hh).trans ((dvd_mul_left _ 271129).trans hdq)
    rw [eq,pow_succ] at ht
    exact nd (Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 2^s) ht)
  have dc : 271129 ∣ r := by
    have h : 271129 ∣ q-1 := (dvd_mul_right _ _).trans hdq
    rw [eq] at h
    exact ((by decide : Nat.Coprime 271129 2).pow_right s).dvd_of_dvd_mul_left h
  refine ⟨q,s,r,hq,?_,hl,eq,Nat.not_even_iff_odd.mp ?_,dc,?_,h1⟩
  · unfold n at hnq
    omega
  · exact fun he => nd (even_iff_two_dvd.mp he)
  · intro he
    apply cover s
    rwa [← he, ← eq,Nat.sub_add_cancel (by omega : 1 ≤ q)]

lemma bigTwo {t : ℕ} (ht : 3 ≤ t) : 2*t < 2^t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih => rw [pow_succ]; omega

end FermatLift

namespace FermatLift
open Nat Finset

/- At large indices assume all Fermat numbers are prime. For an
arbitrary subproduct a and the auxiliary prime q, prove the two
Fermat congruences separately. The valuation of q-1 rules out every
prime divisor contributed by a. -/
set_option maxHeartbeats 1000000 in
lemma lift_of_bound {B M q s r t : ℕ} (bound : ∀ k, good k → k ≤ B)
    (hq : Nat.Prime q) (hb : B < q) (hm : M ≤ s) (eq : q-1 = 2^s*r)
    (odd : Odd r) (dr : 271129 ∣ r) (ho : 2^(271129*2^M) ≡ 1 [MOD q])
    (bt : B ≤ t) (st : s < 2^t) (ts : t + 5075516160 ≤ s) :
    Lifts t r := by
  intro S hS hval
  let a := ∏ i ∈ S, fermatNumber i
  have pos : 0 < a := Finset.prod_pos fun i _ => lt_trans (by decide : 0 < 2)
    (Nat.two_lt_fermatNumber i)
  have hfa (i : ℕ) (hi : i ∈ S) : Nat.Prime (fermatNumber i) := by
    by_contra hn
    have hv := bound _ (composite hn)
    have := (mem_Ico.mp (hS hi)).1
    unfold Nat.fermatNumber at hv
    have := Nat.lt_two_pow_self (n:=i)
    have := Nat.lt_two_pow_self (n:=2^i)
    omega
  have fm (i : ℕ) (hi : i ∈ S) : 2^(s+1) ∣ fermatNumber i - 1 := by
    rw [Nat.fermatNumber,Nat.add_sub_cancel]
    exact Nat.pow_dvd_pow _ (st.trans_le (Nat.pow_le_pow_right (by decide)
      (mem_Ico.mp (hS hi)).1))
  have pf (p : ℕ) (hp : Nat.Prime p) (hd : p ∣ a) : 2^(s+1) ∣ p-1 := by
    obtain ⟨i,hi,hi'⟩ := (Nat.prime_iff.mp hp).exists_mem_finset_dvd hd
    rw [← ((hfa i hi).dvd_iff_eq hp.ne_one).mp hi']; exact fm i hi
  have nq : ¬ 2^(s+1) ∣ q-1 := by
    rw [eq,pow_succ,Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2^s)]
    exact fun hd => Nat.not_even_iff_odd.mpr odd (even_iff_two_dvd.mpr hd)
  have cop : Nat.Coprime q a := hq.coprime_iff_not_dvd.mpr fun h => nq (pf q hq h)
  have ha : 1 ≡ a [MOD 2^(s+1)] := by
    have e (i : ℕ) (hi : i ∈ S) : 1 ≡ fermatNumber i [MOD 2^(s+1)] :=
      (Nat.modEq_iff_dvd' (le_trans (by decide : 1 ≤ 2)
        (Nat.two_lt_fermatNumber i).le)).mpr (fm i hi)
    simpa only [Finset.prod_const_one] using Nat.ModEq.prod e
  have hd : 1 ≡ a [MOD 271129] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    rw [Nat.cast_one]
    unfold a
    rw [Nat.cast_prod]
    exact hval.symm
  have pair : q ≡ q*a [MOD 2^(s+1)] := by simpa only [mul_one] using ha.mul_left q
  have hqt := hq.one_lt
  have hqk : q ≤ q*a := Nat.le_mul_of_pos_right _ pos
  have hk : 1 < q*a := lt_of_lt_of_le hqt hqk
  have hnq : ¬ 2^(s+1) ∣ q*a-1 :=
    fun h => nq ((Nat.modEq_iff_dvd' hqt.le).mp
      (((Nat.modEq_iff_dvd' hk.le).mpr h).trans pair.symm))
  have qr : 1 ≡ q [MOD r] :=
    (Nat.modEq_iff_dvd' hqt.le).mpr (by rw [eq]; exact dvd_mul_left _ _)
  have qs : 1 ≡ q [MOD 2^s] :=
    (Nat.modEq_iff_dvd' hqt.le).mpr (by rw [eq]; exact dvd_mul_right _ _)
  have ds : 2^s ∣ q*a-1 := (Nat.modEq_iff_dvd' hk.le).mp
    (qs.trans (pair.of_dvd (Nat.pow_dvd_pow _ (Nat.le_succ s))))
  have dk : 271129 ∣ q*a-1 := by
    apply (Nat.modEq_iff_dvd' hk.le).mp
    simpa only [one_mul] using (qr.of_dvd dr).mul hd
  have fq : 2^(q*a-1) ≡ 1 [MOD q] := dvdPow ho
    (((by decide : Nat.Coprime 271129 2).pow_right M).mul_dvd_of_dvd_of_dvd dk
      ((Nat.pow_dvd_pow 2 hm).trans ds))
  have fa : 2^(q*a-1) ≡ 1 [MOD a] := by
    apply dvdPow _ ds
    symm
    apply (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide : 0 < 2))).mpr
    have hsub : S ⊆ range s := fun i hi =>
      mem_range.mpr ((mem_Ico.mp (hS hi)).2.trans_le ts)
    have d := Finset.prod_dvd_prod_of_subset S (range s) fermatNumber hsub
    rw [Nat.prod_fermatNumber,Nat.fermatNumber,Nat.add_sub_add_right] at d
    exact d
  have ff := (Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨fq,fa⟩
  have div : q-1 ∣ q*a-1 := by
    by_contra hn
    apply not_le_of_gt (hb.trans_le hqk)
    apply bound
    refine ⟨hk,fromMod hk ff,?_⟩
    intro p hp hv hpd
    rcases hp.dvd_mul.mp hv with h|h
    · rw [← (hq.dvd_iff_eq hp.ne_one).mp h] at hpd
      exact hn hpd
    · exact hnq ((pf p hp h).trans hpd)
  have er : 1 ≡ q*a [MOD r] := (Nat.modEq_iff_dvd' hk.le).mpr
    (dvd_trans (by rw [eq]; exact dvd_mul_left _ _) div)
  have ea : 1 ≡ a [MOD r] := er.trans (by simpa only [one_mul] using qr.symm.mul_right a)
  have ec := (ZMod.natCast_eq_natCast_iff ..).mpr ea
  unfold a at ec
  rw [Nat.cast_one,Nat.cast_prod] at ec
  exact ec.symm

theorem main : Set.Infinite {k : ℕ | good k} := by
  intro hf
  obtain ⟨B,hB⟩ := hf.bddAbove
  obtain ⟨q,s,r,hq,hb,hm,eq,odd,dr,ne,ho⟩ := choose_prime (B+11000000000)
  let t := 780 * ((s-5075516160)/780)
  have ht : 780 ∣ t := dvd_mul_right _ _
  have bounds : 3 ≤ t ∧ B ≤ t ∧ t + 5075516160 ≤ s ∧ s ≤ 2*t := by
    unfold t
    omega
  obtain ⟨ht3,bt,ts,st⟩ := bounds
  have hl := lift_of_bound (B:=B) (fun _ hk => hB hk) hq (by omega)
    hm eq odd dr ho bt (st.trans_lt (bigTwo ht3)) ts
  exact ne (Nat.dvd_antisymm (obstruction hl ht odd) dr)

end FermatLift

theorem Conjectures.Oeis.A316907 : (Set.Infinite {k : ℕ | 1 < k ∧ 2 ^ (k - 1) % k = 1 ∧ ∀ p : ℕ, Nat.Prime p → p ∣ k → ¬ (p - 1 ∣ k - 1)}) := by
  exact FermatLift.main
