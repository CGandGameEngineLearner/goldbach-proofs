import Mathlib

theorem Conjectures.SampleCompression.SevenPointVcTwo : (by
  classical
  let vc (X : Type) (H : Set (X → Bool)) (d : ℕ) : Prop :=
    ∀ D : Finset X, (∀ f : X → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ d
  let real (X : Type) (H : Set (X → Bool)) (S : Finset (X × Bool)) : Prop :=
    ∃ h ∈ H, ∀ x b, (x,b) ∈ S → h x = b
  let comp (X : Type) (H : Set (X → Bool)) (k : ℕ) : Prop :=
    ∃ (enc : Finset (X × Bool) → Finset (X × Bool)) (dec : Finset (X × Bool) → X → Bool),
      ∀ S, real X H S → enc S ⊆ S ∧ (enc S).card ≤ k ∧
        ∀ x b, (x,b) ∈ S → dec (enc S) x = b
  exact (∀ H : Set (Fin 7 → Bool), vc (Fin 7) H 2 → comp (Fin 7) H 2) ∧
    ∃ H : Set (Fin 7 → Bool), vc (Fin 7) H 2 ∧ ¬ comp (Fin 7) H 1) := by
  classical
  constructor
  · intro H hvc
    let vec : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun d f i => if i = d then ((2 ^ (2 ^ d) - 1 : ℕ) <<< (2 ^ d : ℕ))
        else (f i % (2 ^ (2 ^ d))) ||| (f i <<< (2 ^ d : ℕ)))
    have represent (d : ℕ) (s : ℕ → Bool) :
        ∃ j < 2 ^ d, ∀ i < d, (vec d i).testBit j = s i := by
      induction d with
      | zero => exact ⟨0, by decide, by intro i hi; omega⟩
      | succ d ih =>
        obtain ⟨j,hj,hf⟩ := ih
        have ve (i : ℕ) : vec (d+1) i =
            (if i = d then ((2 ^ (2 ^ d) - 1 : ℕ) <<< (2 ^ d : ℕ))
            else (vec d i % (2 ^ (2 ^ d))) ||| (vec d i <<< (2 ^ d : ℕ))) := rfl
        cases hs : s d with
        | false =>
          refine ⟨j, by rw [pow_succ]; omega, ?_⟩
          intro i hi
          by_cases he : i = d
          · subst i
            simp [ve,hs,Nat.not_le.mpr hj]
          · simp [ve,he,hj,Nat.not_le.mpr hj,hf i (by omega)]
        | true =>
          refine ⟨2^d+j, by rw [pow_succ]; omega, ?_⟩
          intro i hi
          have ge : 2 ^ d + j ≥ 2 ^ d := by omega
          have eq : 2 ^ d + j - 2 ^ d = j := by omega
          by_cases he : i = d
          · subst i
            simp [ve,hs,ge,eq,hj]
          · simp [ve,he,ge,eq,Nat.not_lt.mpr ge,hf i (by omega)]
    let full := (2 ^ (2 ^ 14) - 1 : ℕ)
    let label := fun i => vec 14 i
    let present := fun i => vec 14 (7+i)
    let agrees := fun (v : Bool) i => if v then label i else full ^^^ label i
    let codes : List ℕ := [0, 1, 128, 2, 256, 3, 130, 257, 384, 4, 512, 5, 132, 513, 640, 6, 260, 514, 768, 8, 1024, 9, 136, 1025, 1152, 10, 264, 1026, 1280, 12, 520, 1028, 1536, 16, 2048, 17, 144, 2049, 2176, 18, 272, 2050, 2304, 20, 528, 2052, 2560, 24, 1040, 2056, 3072, 32, 4096, 33, 160, 4097, 4224, 34, 288, 4098, 4352, 36, 544, 4100, 4608, 40, 1056, 4104, 5120, 48, 2080, 4112, 6144, 64, 8192, 65, 192, 8193, 8320, 66, 320, 8194, 8448, 68, 576, 8196, 8704, 72, 1088, 8200, 9216, 80, 2112, 8208, 10240, 96, 4160, 8224, 12288]
    let coords : List ℕ := [0,1,2,3,4,5,6]
    let pack : Bool → Bool → ℕ := fun u v =>
      if u then (if v then 0xa01500000140adc2471200000004b0001000b6035d6c3cb05a8c0292600000000002a8000000749c00000a600000cc00280c4020c0e60020000cc0009993700000000001780000000000500003600000000003b1100000630000000d8000000078000000000092000000000000000000300000009a00000000220000000235400c4ad000063000004b01c40750000000006800000000000000000b2000000003680000006b000000c009400000001800000000000002000000000000002b00000800b19160002ec300000000000000011400e6a0000000000510000042000485e00d00000000986000002a008646d2200022005006501c183101a752e else 0x4300400000065a51e8c130000000630003300b20311241b39b2800351600000000000a000000076da000003600000ac00700d003042800328001ac0004913a80000000001c0000000000054000550000000000390d000007300000005a0000001b8000000000010000000000000000000b00000009a0000000027000000061500261cda00053000006901c401d0000000017000000000000000000b6000000001600000004b000000000a400000015800000000000002a0000000000000690000090010c2e0000f5d000000000000000114000340000000000510000049011250a00880000001b460000040003244120000020003252016285a1076a5e)
      else (if v then 0xb01540000160a5c24c9200000004a0003000960116663b37028a0010600000000002a00000007588000003600000a00020080036f2800328001a800069d2f00000000001780000000000520005d00000000003895000004600000005a0000001d800000000009a000000000000000000500000009c000000002b000000061320265a5600023000000101a406d0000000007400000000000000000b2000000003400000005b000000900cc00000031800000000000002000000000000003d600000005583500006c10000000000000000940436c00000000004200000490100853009800000009810000060008402b2c0005101072620002511e122973 else 0x300540000069adce04f680000004e0003300da0156262a375ba20270a00000000002a0000000738a00000e400000c201700d4038c08002b0000b8000e8b0e80000000001500000000000360001c0000000000300b00000430000000ec000000178000000000092000000000000000004d0000000940000000023000000041d00365a5600065000006900640050000000017800000000000000000b6000000001400000004b000000e01ac00000031800000000000000800000000000005980001800a400100016dd0000000000000001d4040380000000000550000009011210d00940000000f4600000480037623a40001101930530086c59a000633)
    let out := fun (p r : ℕ) => p >>> (7 * ((r % 2^14) % 295) : ℕ)
    let cell := fun (p r i : ℕ) =>
      ((if r.testBit i then present i &&& agrees false i else full) &&&
       (if r.testBit (7+i) then present i &&& agrees true i else full)) &&&
       ((full ^^^ present i) ||| agrees ((out p r).testBit i) i)
    let valid := fun p r => coords.foldr (fun i t => cell p r i &&& t) full
    let covered := fun p => codes.foldr (fun r t => valid p r ||| t) 0
    let excluded := fun (u v : Bool) =>
      ((label (0 : Fin 7).val &&& label (1 : Fin 7).val) &&& label (2 : Fin 7).val) ||| ((label (3 : Fin 7).val &&& label (4 : Fin 7).val) &&& label (5 : Fin 7).val) |||
        ((agrees u (0 : Fin 7).val &&& agrees v (3 : Fin 7).val) &&& agrees false (6 : Fin 7).val)
    have certificate : ∀ u v : Bool, excluded u v ||| covered (pack u v) = full := by
      decide +kernel
    let msg := fun r : ℕ => (Finset.univ : Finset (Fin 7 × Bool)).filter
      (fun z => r.testBit (if z.2 then 7+z.1.val else z.1.val) = true)
    have lengths : codes.all (fun r => decide ((msg r).card ≤ 2)) = true := by
      decide +kernel
    have same {r t} (he : msg r = msg t) : r % 2^14 = t % 2^14 := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
      by_cases hj : j < 14
      · simp only [hj,decide_true,Bool.true_and]
        by_cases h7 : j < 7
        · have hh := Finset.ext_iff.mp he (⟨j,h7⟩,false)
          simpa [msg] using hh
        · have hh := Finset.ext_iff.mp he (⟨j-7,by omega⟩,true)
          simpa [msg,show 7+(j-7)=j by omega] using hh
      · simp [hj]
    let key := fun T => if h : ∃ r, msg r = T then h.choose else 0
    have key_eq (r : ℕ) : key (msg r) % 2^14 = r % 2^14 := by
      have ex : ∃ t, msg t = msg r := ⟨r,rfl⟩
      dsimp only [key]
      rw [dif_pos ex]
      exact same ex.choose_spec
    let A : Finset (Fin 7) := {0,1,2}
    let B : Finset (Fin 7) := {3,4,5}
    let C : Finset (Fin 7) := {0,3,6}
    have absent (T : Finset (Fin 7)) (ht : T.card = 3) :
        ∃ f : Fin 7 → Bool, ¬∃ h ∈ H, ∀ x ∈ T, h x = f x := by
      by_contra! hh
      have h := hvc T hh
      omega
    obtain ⟨a,ha⟩ := absent A (by decide)
    obtain ⟨b,hb⟩ := absent B (by decide)
    obtain ⟨c,hc⟩ := absent C (by decide)
    let flip := fun x : Fin 7 => if x.val < 3 then !(a x) else if x.val < 6 then !(b x) else c x
    let u := Bool.xor (c 0) (flip 0)
    let v := Bool.xor (c 3) (flip 3)
    let p := pack u v
    let tr := fun z : Fin 7 × Bool => (z.1, Bool.xor z.2 (flip z.1))
    have ixor (s t : Bool) : Bool.xor (Bool.xor s t) t = s := by cases s <;> cases t <;> decide
    have invol (T : Finset (Fin 7 × Bool)) : (T.image tr).image tr = T := by
      rw [Finset.image_image]
      have hh : (tr ∘ tr) = id := by
        funext z
        rcases z with ⟨i,t⟩
        simp [tr,ixor]
      rw [hh,Finset.image_id]
    let dec := fun (T : Finset (Fin 7 × Bool)) (x : Fin 7) =>
      Bool.xor ((out p (key (T.image tr))).testBit x.val) (flip x)
    have sol (S : Finset (Fin 7 × Bool)) (hS : ∃ h ∈ H, ∀ x y, (x,y) ∈ S → h x = y) :
        ∃ T ⊆ S, T.card ≤ 2 ∧ ∀ x y, (x,y) ∈ S → dec T x = y := by
      obtain ⟨h,hh,hfits⟩ := hS
      let g := fun x => Bool.xor (h x) (flip x)
      let at7 := fun i : ℕ => (⟨i % 7, by omega⟩ : Fin 7)
      let bits := fun i : ℕ =>
        if i < 7 then g (at7 i) else decide ((at7 i,h (at7 i)) ∈ S)
      obtain ⟨j,hj,hbit⟩ := represent 14 bits
      have ff : full.testBit j = true := by
        dsimp only [full]
        rw [Nat.testBit_two_pow_sub_one]
        exact decide_eq_true hj
      have ll (x : Fin 7) : (label x.val).testBit j = g x := by
        have h0 : at7 x.val = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)
        rw [show label x.val = vec 14 x.val by rfl,hbit _ (by omega)]
        simp [bits,h0,x.isLt]
      have pp (x : Fin 7) : (present x.val).testBit j = decide ((x,h x) ∈ S) := by
        have h0 : at7 (7+x.val) = x := by apply Fin.ext; simp [at7,Nat.add_mod,x.isLt,Nat.mod_eq_of_lt x.isLt]
        rw [show present x.val = vec 14 (7+x.val) by rfl,hbit _ (by omega)]
        simp [bits,h0]
      have aa (z : Bool) (x : Fin 7) : (agrees z x.val).testBit j = true ↔ g x = z := by
        cases z <;> cases hx : g x <;> simp [agrees,ll x,ff,hx]
      have xor1 (s t : Bool) : Bool.xor s (!t) = true → s = t := by cases s <;> cases t <;> decide
      have xor2 (s t z : Bool) : Bool.xor s z = Bool.xor t z → s = t := by cases s <;> cases t <;> cases z <;> decide
      have hz : (excluded u v).testBit j ≠ true := by
        intro bad
        simp only [excluded,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true] at bad
        rcases bad with ((⟨⟨e0,e1⟩,e2⟩ | ⟨⟨e3,e4⟩,e5⟩) | ⟨⟨e0,e3⟩,e6⟩)
        · apply ha
          refine ⟨h,hh,?_⟩
          intro x hx
          simp only [A,Finset.mem_insert,Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact xor1 _ _ ((ll 0).symm.trans e0)
          · exact xor1 _ _ ((ll 1).symm.trans e1)
          · exact xor1 _ _ ((ll 2).symm.trans e2)
        · apply hb
          refine ⟨h,hh,?_⟩
          intro x hx
          simp only [B,Finset.mem_insert,Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact xor1 _ _ ((ll 3).symm.trans e3)
          · exact xor1 _ _ ((ll 4).symm.trans e4)
          · exact xor1 _ _ ((ll 5).symm.trans e5)
        · apply hc
          refine ⟨h,hh,?_⟩
          intro x hx
          simp only [C,Finset.mem_insert,Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact xor2 _ _ (flip 0) ((aa u 0).mp e0)
          · exact xor2 _ _ (flip 3) ((aa v 3).mp e3)
          · have h6 : Bool.xor (h 6) (c 6) = false := (aa false 6).mp e6
            exact (show ∀ s t : Bool, Bool.xor s t = false → s = t by decide) _ _ h6
      have good : (covered p).testBit j = true := by
        have he := congrArg (fun w : ℕ => w.testBit j) (certificate u v)
        change (excluded u v ||| covered p).testBit j = full.testBit j at he
        rw [Nat.testBit_or,ff,Bool.or_eq_true] at he
        exact he.resolve_left hz
      have extract (L : List ℕ) :
          (L.foldr (fun r t => valid p r ||| t) 0).testBit j = true →
          ∃ r ∈ L, (valid p r).testBit j = true := by
        induction L with
        | nil => simp
        | cons r L ih =>
          rw [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true]
          rintro (hr|hl)
          · exact ⟨r,by simp,hr⟩
          · obtain ⟨q,hq,hv⟩ := ih hl
            exact ⟨q,by simp [hq],hv⟩
      obtain ⟨r,hr,hv⟩ := extract codes good
      have read (L : List ℕ) :
          (L.foldr (fun i t => cell p r i &&& t) full).testBit j = true →
          ∀ i ∈ L, (cell p r i).testBit j = true := by
        induction L with
        | nil => simp
        | cons a L ih =>
          rw [List.foldr_cons,Nat.testBit_and,Bool.and_eq_true]
          rintro ⟨ha,ht⟩ i hi
          rcases List.mem_cons.mp hi with rfl|hi
          · exact ha
          · exact ih ht i hi
      have cr (x : Fin 7) := read coords hv x.val (by fin_cases x <;> decide)
      have pass (x : Fin 7) :
          (r.testBit x.val = true → (x,h x) ∈ S ∧ g x = false) ∧
          (r.testBit (7+x.val) = true → (x,h x) ∈ S ∧ g x = true) ∧
          ((x,h x) ∈ S → g x = (out p r).testBit x.val) := by
        have he := cr x
        simp only [cell,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_or,Bool.or_eq_true] at he
        refine ⟨?_,?_,?_⟩
        · intro h0
          have h1 := he.1.1
          simp only [h0,if_true,Nat.testBit_and,Bool.and_eq_true,pp x,decide_eq_true_eq,aa false x] at h1
          exact h1
        · intro h0
          have h1 := he.1.2
          simp only [h0,if_true,Nat.testBit_and,Bool.and_eq_true,pp x,decide_eq_true_eq,aa true x] at h1
          exact h1
        · intro hx
          apply (aa _ x).mp
          exact he.2.resolve_left (by simp [ff,pp x,hx])
      refine ⟨(msg r).image tr,?_,?_,?_⟩
      · intro z hz'
        obtain ⟨⟨x,y⟩,hxy,rfl⟩ := Finset.mem_image.mp hz'
        have bit := (Finset.mem_filter.mp hxy).2
        have got : (x,h x) ∈ S ∧ g x = y := by
          cases y
          · exact (pass x).1 bit
          · exact (pass x).2.1 bit
        have hx : Bool.xor y (flip x) = h x := by rw [← got.2];simp [g,ixor]
        change (x,Bool.xor y (flip x)) ∈ S
        rw [hx]
        exact got.1
      · apply Finset.card_image_le.trans
        exact of_decide_eq_true (List.all_eq_true.mp lengths r hr)
      · intro x y hxy
        have hy := hfits x y hxy
        have hs : (x,h x) ∈ S := by rwa [hy]
        have hkey : out p (key (msg r)) = out p r := by simp only [out,key_eq]
        dsimp only [dec]
        rw [invol,hkey,← (pass x).2.2 hs]
        simpa [g,ixor] using hy
    let enc := fun S => if h : ∃ f ∈ H, ∀ x y, (x,y) ∈ S → f x = y then (sol S h).choose else ∅
    refine ⟨enc,dec,?_⟩
    intro S hs
    dsimp only [enc]
    rw [dif_pos hs]
    exact (sol S hs).choose_spec
  · let H := {h : Fin 7 → Bool | ∀ D : Finset (Fin 7), (∀ i ∈ D, h i = true) → D.card ≤ 2}
    refine ⟨H,?_,?_⟩
    · intro D sh
      obtain ⟨h,hh,hall⟩ := sh (fun _ => true)
      exact hh D hall
    · rintro ⟨enc,dec,ok⟩
      let rows := (Finset.univ : Finset (Fin 7)).powersetCard 2
      let samples := fun T : Finset (Fin 7) =>
        (Finset.univ : Finset (Fin 7)).image (fun x => (x,decide (x ∈ T)))
      let keys := (Finset.univ : Finset (Fin 7 × Bool)).powersetCard 1 ∪ {∅}
      have works (T) (hT : T ∈ rows) :
          (enc (samples T)).card ≤ 1 ∧ ∀ x : Fin 7, dec (enc (samples T)) x = decide (x ∈ T) := by
        have ht := (Finset.mem_powersetCard.mp hT).2
        have valid : (fun i => decide (i ∈ T)) ∈ H := by
          intro D hd
          apply (Finset.card_le_card (show D ⊆ T from ?_)).trans ht.le
          intro i hi
          exact of_decide_eq_true (hd i hi)
        have hf := ok (samples T) ⟨_,valid,by
          intro x y hxy
          obtain ⟨i,_,e⟩ := Finset.mem_image.mp hxy
          simp only [Prod.mk.injEq] at e
          simpa [e.1] using e.2⟩
        exact ⟨hf.2.1,fun i => hf.2.2 i _ (Finset.mem_image.mpr ⟨i,by simp,rfl⟩)⟩
      have count : rows.card ≤ keys.card := by
        apply Finset.card_le_card_of_injOn (fun T => enc (samples T))
        · intro T hT
          have h := (works T hT).1
          rcases Nat.eq_zero_or_pos (enc (samples T)).card with h0|h1
          · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr (Finset.card_eq_zero.mp h0))
          · exact Finset.mem_union_left _ (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,Nat.le_antisymm h h1⟩)
        · intro T hT U hU eq
          change enc (samples T) = enc (samples U) at eq
          ext i
          have he := (works T hT).2 i
          rw [eq,(works U hU).2] at he
          simpa using he.symm
      have low : rows.card = 21 := by
        dsimp only [rows]
        rw [Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
        decide
      have high : keys.card ≤ 15 := by
        apply (Finset.card_union_le _ _).trans
        rw [Finset.card_powersetCard]
        simp
      omega
