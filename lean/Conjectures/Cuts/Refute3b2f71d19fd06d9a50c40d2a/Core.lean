import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.List.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Data.Nat.GCD.Basic

section
namespace DN32

def frame (j i : ℕ) := 20747636911 + 2*(j + 3486784401*i)

def flat (w k : ℕ) := (w >>> (18*k)) % 262144

lemma flat_succ (w k : ℕ) : flat w (k+1) = flat (w >>> 18) k := by
  unfold flat
  rw [show 18*(k+1) = 18+18*k by omega,Nat.shiftRight_add]

def orient : Bool → ℕ → ℕ
  | false, k => k
  | true, k => 232220 - k

def banner (rev : Bool) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,q =>
    let k := q % 262144
    (1 <<< (orient rev k)) ||| banner rev n (q >>> 18)

def veil : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 0
  | n+1,q,t =>
    let z := ((t % 1024+992)/1024) <<< (q % 262144)
    z ||| veil n (q >>> 18) (t >>> 18)

lemma banner_iff (rev : Bool) (n q k : ℕ) :
    (banner rev n q).testBit k = true ↔
      ∃ i < n, orient rev (flat q i) = k := by
  induction n generalizing q with
  | zero => simp [banner]
  | succ n ih =>
    rw [banner,Nat.testBit_or,Bool.or_eq_true,Nat.one_shiftLeft,
      Nat.testBit_two_pow,decide_eq_true_eq,ih]
    constructor
    · rintro (a|⟨i,hi,e⟩)
      · exact ⟨0,Nat.zero_lt_succ _,by simpa [flat] using a⟩
      · exact ⟨i+1,Nat.succ_lt_succ hi,by rw [flat_succ]; exact e⟩
    · rintro ⟨_|i,hi,e⟩
      · left
        simpa [flat] using e
      · right
        exact ⟨i,Nat.lt_of_succ_lt_succ hi,by rwa [flat_succ] at e⟩

lemma veil_on {n q t i : ℕ} (hi : i < n) (ht : 32 ≤ flat t i % 1024) :
    (veil n q t).testBit (flat q i) = true := by
  induction n generalizing i q t with
  | zero => omega
  | succ n ih =>
    rw [veil,Nat.testBit_or,Bool.or_eq_true]
    cases i with
    | zero =>
      left
      have h : (t % 1024+992)/1024 = 1 := by simp [flat] at ht; omega
      rw [h,Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_true_eq]
      simp [flat]
    | succ i =>
      right
      rw [flat_succ] at ht ⊢
      exact ih (Nat.lt_of_succ_lt_succ hi) ht

def grain (j : ℕ) := frame j 0 * frame j 1 * frame j 2

def names (r : ℕ) : ℕ → ℕ → List ℕ
  | 0,_ => []
  | n+1,q => (r+15015*(q % 262144)) :: names r n (q >>> 18)

lemma mem_names {n i : ℕ} (h : i < n) (r q : ℕ) :
    r+15015*flat q i ∈ names r n q := by
  induction n generalizing i q with
  | zero => omega
  | succ n ih =>
    rw [names,List.mem_cons]
    cases i with
    | zero => left; simp [flat]
    | succ i => right; rw [flat_succ]; exact ih (Nat.lt_of_succ_lt_succ h) _

def mass (r : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 1
  | n+1,q => grain (r+15015*(q % 262144)) * mass r n (q >>> 18)

structure Shelf where
  r : ℕ
  n : ℕ
  q : ℕ
  t : ℕ
  up : {x : ℕ // x = banner false n q}
  down : {x : ℕ // x = banner true n q}
  live : {x : ℕ // x = veil n q t}
  wt : {x : ℕ // x = mass r n q}

abbrev Book := ℕ → Shelf

def point (L : Book) (c : ℕ) :=
  let b := L (c/256)
  b.r + 15015 * flat b.q (c % 256)

def stamp (L : Book) (c : ℕ) := flat (L (c/256)).t (c % 256)
def rank (L : Book) (rev : Bool) (c : ℕ) :=
  if rev then stamp L c / 1024 else stamp L c % 1024

def keyed (L : Book) (c : ℕ) : Bool :=
  (c/256 < 1280) && (c % 256 < (L (c/256)).n)

def pages (b : Shelf) : List ℕ := names b.r b.n b.q
def vault (L : Book) : List ℕ := (List.range 1280).flatMap fun i => pages (L i)

lemma point_mem {L : Book} {x : ℕ} (hx : keyed L x = true) : point L x ∈ vault L := by
  simp only [keyed,Bool.and_eq_true,decide_eq_true_eq] at hx
  exact List.mem_flatMap.mpr ⟨_,List.mem_range.mpr hx.1,
    mem_names hx.2 _ _⟩

def rejects (j c : ℕ) : Bool :=
  let x := frame j (c % 3)
  if c < 380000 then
    let d := 2*(c/3)+1
    (1 < d) && (d < 82990547640-x) && (82990547640-x) % d == 0
  else if c < 500000 then
    let d := 2*((c-380000)/3)+1
    let y := frame j ((c-380000) % 3)
    (1 < d) && (d < 4363) && y % d == 0 && (d^3 ≤ 82990547640)
  else
    let y := frame j ((c-500000) % 3)
    y.sqrt^2 == y

def screened (r : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 0
  | n+1,w,q =>
    let z := q + w % 2048
    let d := w / 2048 % 524288
    (if rejects (r+15015*z) d then 1 <<< z else 0) |||
      screened r n (w >>> 30) (z+1)

lemma screen_good {j : ℕ} (hj : ∀ c, rejects j c ≠ true) (n w q : ℕ) :
    (screened (j % 15015) n w q).testBit (j/15015) = false := by
  induction n generalizing w q with
  | zero => simp [screened]
  | succ n ih =>
    rw [screened,Nat.testBit_or,ih,Bool.or_false]
    split
    · rename_i h
      rw [Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_false_iff_not]
      intro e
      rw [e,Nat.mod_add_div] at h
      exact hj _ h
    · exact Nat.zero_testBit _

def inspected (b : Shelf) (front n w : ℕ) : Bool :=
  b.n ≤ 256 && (front &&& (b.up.val ||| screened b.r n w 0)) == front

structure Admission (A : Finset ℕ) (L : Book) (address : ℕ → ℕ) : Prop where
  lookup : ∀ j ∈ A, address (j % 15015) < 1280 ∧
    (L (address (j % 15015))).r = j % 15015
  found : ∀ j ∈ A, ∃ c, keyed L c = true ∧ point L c = j ∧
    c/256 = address (j % 15015)

lemma findSlot {j : ℕ} {b : Shelf} {front n w : ℕ}
    (hc : ∀ c, rejects j c ≠ true) (hr : b.r = j % 15015)
    (hw : front.testBit (j/15015) = true)
    (h : inspected b front n w = true) :
    ∃ i < b.n, i < 256 ∧ flat b.q i = j/15015 := by
  simp only [inspected,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  have he := congrArg (fun a : ℕ => a.testBit (j/15015)) h.2
  simp only [Nat.testBit_and,Nat.testBit_or,hw,Bool.true_and,hr,screen_good hc,
    Bool.or_false,b.up.property,banner_iff] at he
  obtain ⟨i,hi,e⟩ := he
  exact ⟨_,hi,by omega,e⟩

lemma catalogue {A : Finset ℕ} {L : Book} {addr : ℕ → ℕ}
    (find : ∀ j ∈ A, addr (j % 15015) < 1280 ∧
      (L (addr (j % 15015))).r = j % 15015)
    (ok : ∀ j ∈ A, ∃ i < (L (addr (j % 15015))).n, i < 256 ∧
      flat (L (addr (j % 15015))).q i = j/15015) :
    Admission A L addr := by
  refine ⟨find,?_⟩
  intro j hj
  obtain ⟨ha,hb⟩ := find j hj
  obtain ⟨i,hi,hi',he⟩ := ok j hj
  let c := 256*addr (j % 15015)+i
  have a : c/256 = addr (j % 15015) := by unfold c; omega
  have d : c % 256 = i := by unfold c; omega
  refine ⟨c,?_,?_,a⟩
  · simp [keyed,a,d,ha,hi]
  · simp only [point,a,d,he,hb,Nat.mod_add_div]

lemma Admission.covers {A : Finset ℕ} {L : Book} {addr : ℕ → ℕ}
    (H : Admission A L addr) {j : ℕ} (hj : j ∈ A) : j ∈ vault L := by
  obtain ⟨c,hc,rfl,_⟩ := H.found j hj
  exact point_mem hc

lemma Admission.segment {A : Finset ℕ} {L : Book} {addr : ℕ → ℕ}
    (H : Admission A L addr) {j c : ℕ} (hj : j ∈ A)
    (hc : c/256 = addr (j % 15015)) (he : point L c = j) :
    flat (L (addr (j % 15015))).q (c % 256) = j/15015 := by
  have e := (H.lookup j hj).2
  simp only [point,hc,e] at he
  omega

lemma Admission.view {A : Finset ℕ} {L : Book} {addr : ℕ → ℕ}
    (H : Admission A L addr) {j : ℕ} (hj : j ∈ A) :
    (L (addr (j % 15015))).up.val.testBit (j/15015) = true ∧
    (L (addr (j % 15015))).down.val.testBit (232220-j/15015) = true := by
  obtain ⟨c,hc,he,ha⟩ := H.found j hj
  have hq := H.segment hj ha he
  simp only [keyed,Bool.and_eq_true,decide_eq_true_eq,ha] at hc
  rw [(L _).up.property,(L _).down.property,banner_iff,banner_iff]
  exact ⟨⟨_,hc.2,hq⟩,⟨_,hc.2,by simp [orient,hq]⟩⟩

lemma Admission.visible {A : Finset ℕ} {L : Book} {addr : ℕ → ℕ}
    (H : Admission A L addr) {j : ℕ} (hj : j ∈ A)
    (hv : ∀ c, keyed L c = true → point L c = j → 32 ≤ stamp L c % 1024) :
    (L (addr (j % 15015))).live.val.testBit (j/15015) = true := by
  obtain ⟨c,hc,he,ha⟩ := H.found j hj
  have ht := hv c hc he
  have hq := H.segment hj ha he
  simp only [keyed,Bool.and_eq_true,decide_eq_true_eq,ha] at hc
  simp only [stamp,ha] at ht
  rw [(L _).live.property,← hq]
  exact veil_on hc.2 ht

end DN32
end

section
namespace DN32

def through (P : ℕ → Prop) (lo hi : ℕ) := ∀ i, lo ≤ i → i < hi → P i

lemma through.join {P : ℕ → Prop} {lo mid hi : ℕ}
    (a : through P lo mid) (b : through P mid hi) : through P lo hi := by
  intro i hi hj
  by_cases p : i < mid
  · exact a i hi p
  exact b i (by omega) hj

def scan (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0,_ => true
  | n+1,i => f i && scan f n (i+1)

lemma scan_ok {f : ℕ → Bool} {i n : ℕ} (h : scan f n i = true) :
    through (fun j => f j = true) i (i+n) := by
  induction n generalizing i with
  | zero => intro a ha hb; omega
  | succ n ih =>
    rw [scan,Bool.and_eq_true] at h
    intro a ha hb
    rcases eq_or_lt_of_le ha with rfl|e
    · exact h.1
    exact ih h.2 _ e (by omega)

lemma mass_ok (r n q : ℕ) :
    mass r n q = ((names r n q).map grain).prod := by
  induction n generalizing q with
  | zero => simp [mass,names]
  | succ n ih => rw [mass,names,List.map_cons,List.prod_cons,ih]

def pageWeight (L : Book) (i n : ℕ) :=
  ((List.range' i n).map fun x => (L x).wt.val).prod

lemma accum_list (f g : ℕ → ℕ) (u : ℕ → List ℕ)
    (h : ∀ i, f i = ((u i).map g).prod) (t : List ℕ) :
    (t.map f).prod = ((t.flatMap u).map g).prod := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons,List.prod_cons,List.flatMap_cons,List.map_append,List.prod_append]
    exact congrArg₂ (· * ·) (h a) ih

lemma pages_list (L : Book) (t : List ℕ) :
    (t.map fun i => (L i).wt.val).prod = ((t.flatMap (fun i => pages (L i))).map grain).prod :=
  accum_list _ _ _ (fun i => (L i).wt.property.trans (mass_ok _ _ _)) _

lemma pages_range (L : Book) (n : ℕ) :
    pageWeight L 0 n = (((List.range n).flatMap fun i => pages (L i)).map grain).prod := by
  unfold pageWeight
  rw [← List.range_eq_range']
  exact pages_list L _

lemma pages_ok (L : Book) :
    pageWeight L 0 1280 = ((vault L).map grain).prod :=
    pages_range L 1280

lemma pageWeight_parts (L : Book) (i n m : ℕ) :
    pageWeight L i (n+m) = pageWeight L i n * pageWeight L (i+n) m := by
  unfold pageWeight
  rw [← List.range'_append_1,List.map_append,List.prod_append]

def unpack : ℕ → ℕ → List ℕ
  | 0,_ => []
  | n+1,w => w % 524288 :: unpack n (w >>> 19)

lemma unpack_len (n w : ℕ) : (unpack n w).length = n := by
  induction n generalizing w <;> simp_all [unpack]

structure Ticket where
  d : ℕ
  n : ℕ
  w : ℕ

def Ticket.ids (G : Ticket) := unpack G.n G.w
def Ticket.coords (G : Ticket) (L : Book) := G.ids.map (point L)
abbrev Ledger := ℕ → Ticket

def readTicket (n data i : ℕ) : Ticket :=
  let word := data >>> ((23 + 19*n)*i)
  ⟨2*(word % 8388608)+1,n,word >>> 23⟩

def touches (d j : ℕ) : Bool :=
  frame j 0 % d == 0 || frame j 1 % d == 0 || frame j 2 % d == 0

def checks (L : Book) (d : ℕ) : ℕ → List ℕ → Bool
  | _,[] => true
  | last,c::cs =>
    let j := point L c
    keyed L c && (last < j) && touches d j && checks L d j cs

def rightSize (G : Ticket) : Bool :=
  (1 < G.d) && (G.d ≤ 9218586) && (6973568802 % G.d != 0) && (13947137604 % G.d != 0)

def eligible (L : Book) (G : Ticket) : Bool := rightSize G && checks L G.d 0 G.ids

lemma coords_len (G : Ticket) (L : Book) : (G.coords L).length = G.n := by
  rw [Ticket.coords,List.length_map,Ticket.ids,unpack_len]

lemma checks_ok {L : Book} {d a : ℕ} {u : List ℕ} (h : checks L d a u = true) :
    (u.map (point L)).Nodup ∧ ∀ j ∈ u.map (point L), a < j ∧ j ∈ vault L ∧ touches d j = true := by
  induction u generalizing a with
  | nil => simp
  | cons i l ih =>
    simp only [checks,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨hu,hi⟩,hh⟩,hr⟩ := h
    obtain ⟨hn,hw⟩ := ih hr
    rw [List.map_cons]
    constructor
    · exact List.nodup_cons.mpr ⟨fun h => (lt_irrefl _ (hw _ h).1),hn⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · exact ⟨hi,point_mem hu,hh⟩
      · obtain ⟨hl,hj,ha⟩ := hw _ hj
        exact ⟨hi.trans hl,hj,ha⟩

lemma grain_dvd {d j : ℕ} (h : touches d j = true) : d ∣ grain j := by
  simp only [touches,Bool.or_eq_true,beq_iff_eq] at h
  unfold grain
  rcases h with (h|h)|h
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h) _) _
  · exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h) _

lemma repeat_dvd {a b : List ℕ} {d : ℕ} (ha : a.Nodup)
    (hb : ∀ x ∈ a, x ∈ b ∧ d ∣ grain x) :
    d^a.length ∣ (b.map grain).prod := by
  induction a generalizing b with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hn,hu⟩ := List.nodup_cons.mp ha
    obtain ⟨hx,hd⟩ := hb x (List.mem_cons_self)
    have hh : ∀ y ∈ xs, y ∈ b.erase x ∧ d ∣ grain y := by
      intro y hy
      have h := hb _ (List.mem_cons_of_mem _ hy)
      exact ⟨(List.mem_erase_of_ne (by rintro rfl; exact hn hy)).mpr h.1,h.2⟩
    rw [((List.perm_cons_erase hx).map grain).prod_eq,List.map_cons,List.prod_cons,
        List.length_cons,pow_succ']
    exact Nat.mul_dvd_mul hd (ih hu hh)

structure Totals where
  p : ℕ
  q : ℕ
  r : ℕ

def unity : Totals := ⟨1,1,0⟩
def unitOf (G : Ticket) : Totals := ⟨G.d,G.d^G.n,1⟩
def merge (X Y : Totals) : Totals :=
  ⟨X.p*Y.p,X.q*Y.q,X.r*Y.p+X.p*Y.r⟩

def consistent (X : Totals) := ∀ d, Nat.Coprime d X.p → Nat.Coprime d X.q
def occurs (G : Ticket) (X : Totals) : Prop :=
  G.d ∣ X.p ∧ (Nat.Coprime G.d X.r →
    ∃ m, X.q = G.d^G.n*m ∧ Nat.Coprime G.d m)

lemma unit_ok (G : Ticket) : consistent (unitOf G) ∧ occurs G (unitOf G) := by
  exact ⟨fun _ h => h.pow_right _,dvd_refl _,fun _ => ⟨1,(mul_one _).symm,Nat.coprime_one_right _⟩⟩

lemma consistent.merge {X Y : Totals} (hs : consistent X) (ht : consistent Y) :
    consistent (DN32.merge X Y) := by
  intro d h
  obtain ⟨u,v⟩ := Nat.coprime_mul_iff_right.mp h
  exact (hs _ u).mul_right (ht _ v)

lemma occurs.extend {G : Ticket} {X Y : Totals} (h : occurs G X) (ht : consistent Y) :
    occurs G (merge X Y) := by
  refine ⟨dvd_mul_of_dvd_left h.1 _,fun hxy => ?_⟩
  have hg : Nat.Coprime G.d (X.r*Y.p) :=
    (Nat.coprime_add_iff_left (dvd_mul_of_dvd_left h.1 Y.r)).mp hxy
  obtain ⟨u,v⟩ := Nat.coprime_mul_iff_right.mp hg
  obtain ⟨m,e,w⟩ := h.2 u
  refine ⟨m*Y.q,?_,w.mul_right (ht _ v)⟩
  change X.q*Y.q = _
  rw [e,mul_assoc]

lemma merge_comm (X Y : Totals) : merge X Y = merge Y X := by
  unfold merge
  rw [mul_comm X.p Y.p,mul_comm X.q Y.q,mul_comm X.r Y.p,mul_comm X.p Y.r,add_comm]

def collects (D : Ledger) (i j : ℕ) (X : Totals) : Prop :=
  consistent X ∧ through (fun a => occurs (D a) X) i j

lemma collects.link {D : Ledger} {i j k : ℕ} {X Y : Totals}
    (hx : collects D i j X) (hy : collects D j k Y) : collects D i k (merge X Y) := by
  refine ⟨hx.1.merge hy.1,fun a h k => ?_⟩
  by_cases p : a < j
  · exact (hx.2 a h p).extend hy.1
  · rw [merge_comm]
    exact (hy.2 a (by omega) k).extend hx.1

def collect (D : Ledger) : ℕ → ℕ → Totals
  | 0,_ => unity
  | n+1,i => merge (unitOf (D i)) (collect D n (i+1))

lemma collect_ok (D : Ledger) (n i : ℕ) : collects D i (i+n) (collect D n i) := by
  induction n generalizing i with
  | zero =>
    exact ⟨fun _ _ => Nat.coprime_one_right _,fun _ h k => False.elim (by omega)⟩
  | succ n ih =>
    have f : collects D i (i+1) (unitOf (D i)) := by
      refine ⟨(unit_ok _).1,fun a h k => ?_⟩
      rw [show a = i by omega]
      exact (unit_ok _).2
    rw [collect,show i+(n+1) = i+1+n by omega]
    exact f.link (ih _)

def certified (X : Totals) (W u : ℕ) : Bool :=
  (W % X.q == 0) && ((X.r*(W/X.q)*u) % X.p == 1)

lemma certified.bound {G : Ticket} {X : Totals} {W u : ℕ}
    (h : certified X W u = true) (ho : occurs G X) (hd : 1 < G.d) :
    ¬ G.d^(G.n+1) ∣ W := by
  simp only [certified,Bool.and_eq_true,beq_iff_eq] at h
  have hq : X.q ∣ W := Nat.dvd_of_mod_eq_zero h.1
  have hr : Nat.Coprime X.p (X.r*(W/X.q)*u) := by
    change Nat.gcd _ _ = 1
    rw [Nat.gcd_rec,h.2,Nat.gcd_one_left]
  have hc := Nat.Coprime.of_dvd_left ho.1 hr
  obtain ⟨a,b⟩ := Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_right.mp hc).1
  obtain ⟨m,e,f⟩ := ho.2 a
  intro hbad
  have ww : W = G.d^G.n*(m*(W/X.q)) := by rw [← mul_assoc,← e,Nat.mul_div_cancel' hq]
  rw [ww,pow_succ] at hbad
  have hpos : 0 < G.d^G.n := Nat.pow_pos (by omega)
  have hh := (Nat.mul_dvd_mul_iff_left hpos).mp hbad
  have he := (f.mul_right b).eq_one_of_dvd hh
  omega

structure Complete (A : Finset ℕ) (L : Book) (G : Ticket) : Prop where
  small : rightSize G = true
  uniq : (G.coords L).Nodup
  hit : ∀ j ∈ G.coords L, touches G.d j = true
  cover : ∀ j ∈ A, G.d ∣ grain j → j ∈ G.coords L

lemma completeness {A : Finset ℕ} {L : Book} {addr : ℕ → ℕ}
    {X : Totals} {u : ℕ} {G : Ticket}
    (H : Admission A L addr) (h : certified X (pageWeight L 0 1280) u = true)
    (he : eligible L G = true) (ho : occurs G X) : Complete A L G := by
  obtain ⟨hs,hc⟩ := Bool.and_eq_true_iff.mp he
  obtain ⟨hn,hw⟩ := checks_ok hc
  refine ⟨hs,hn,fun j hj => (hw _ hj).2.2,?_⟩
  intro j hj hd
  by_contra hm
  have hv : ∀ y ∈ j::G.coords L, y ∈ vault L ∧ G.d ∣ grain y := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact ⟨H.covers hj,hd⟩
    exact ⟨(hw _ hy).2.1,grain_dvd (hw _ hy).2.2⟩
  have hh := repeat_dvd (List.nodup_cons.mpr ⟨hm,hn⟩) hv
  rw [List.length_cons,coords_len,← pages_ok] at hh
  have h₁ : 1 < G.d := by
    simp only [rightSize,Bool.and_eq_true,decide_eq_true_eq] at hs
    exact hs.1.1.1
  exact certified.bound h ho h₁ hh
end DN32
end

section
namespace DN32

def axis (v : ℕ) : ℕ :=
  if v % 3 = 0 then if v % 5 = 3 then 0 else 1 else if v % 5 = 3 then 2 else 3

def mate (add : Bool) (h m u : ℕ) := if add then (h+m-u) % m else (h+u) % m

def segment (add : Bool) (h a b : ℕ) : Prop := if add then a+b=h else a+h=b

lemma mate_15 {add : Bool} {h a b : ℕ} (hs : segment add h a b) :
    mate add h 15 (a % 15) = b % 15 := by
  cases add <;> simp [segment,mate] at hs ⊢ <;> omega

lemma mate_1001 {add : Bool} {h a b : ℕ} (hs : segment add h a b) :
    mate add (h % 1001) 1001 (a % 1001) = b % 1001 := by
  cases add <;> simp [segment,mate] at hs ⊢ <;> omega

structure Strip where
  n : ℕ
  code : ℕ

structure Guide where
  permit : ℕ
  mirror : ℕ
  order : ℕ
  restore : ℕ
  casesAt : Bool → ℕ → Strip

def seat (G : Guide) (u : ℕ) := 4*((G.order >>> (9*u)) % 512)
def address (G : Guide) (r : ℕ) := seat G (r % 1001) + axis (r % 15)

def recover (G : Guide) (w : ℕ) := (G.restore >>> (10*(w % 512))) % 1024

def represented (G : Guide) (add : Bool) (h w : ℕ) :=
  let u := recover G w
  if seat G u == 4*(w % 512) && seat G (mate add h 1001 u) == 4*((w >>> 9) % 512)
  then 1 <<< u else 0

def decade (G : Guide) (add : Bool) (h : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,w => represented G add h w ||| decade G add h n (w >>> 18)

def sweep (f : ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0,_ => true
  | n+1,w => f (w % 512) ((w >>> 9) % 512) && sweep f n (w >>> 18)

lemma represented_ok {G : Guide} {add : Bool} {h w x : ℕ}
    (h₀ : (represented G add h w).testBit x = true) :
    seat G x = 4*(w % 512) ∧
    seat G (mate add h 1001 x) = 4*((w >>> 9) % 512) := by
  simp only [represented] at h₀
  split at h₀
  · rename_i h₁
    rw [Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_true_eq] at h₀
    rw [← h₀]
    simpa only [Bool.and_eq_true,beq_iff_eq] using h₁
  simp at h₀

lemma sweep_ok {G : Guide} {add : Bool} {h : ℕ} {f : ℕ → ℕ → Bool} {n w x : ℕ}
    {a b : ℕ} (hs : sweep (fun u z => f (4*u+a) (4*z+b)) n w = true)
    (hx : (decade G add h n w).testBit x = true) :
    f (seat G x+a) (seat G (mate add h 1001 x)+b) = true := by
  induction n generalizing w with
  | zero => simp [decade] at hx
  | succ n ih =>
    rw [sweep,Bool.and_eq_true] at hs
    rw [decade,Nat.testBit_or,Bool.or_eq_true] at hx
    rcases hx with e|t
    · obtain ⟨l,r⟩ := represented_ok e
      rw [l,r]
      exact hs.1
    exact ih hs.2 t

def lane (G : Guide) (add : Bool) (h : ℕ) : ℕ :=
  let p := if add then G.mirror else G.permit
  let d := if add then (1001-h) % 1001 else h
  G.permit &&& ((p ||| (p <<< 1001)) >>> d)

def stripCheck (G : Guide) (add : Bool) (h : ℕ) : Bool :=
  let u := G.casesAt add h
  let p := lane G add h
  p &&& decade G add h u.n u.code == p

structure Routes (A : Finset ℕ) (G : Guide) : Prop where
  has : ∀ j ∈ A, G.permit.testBit (j % 1001) = true ∧
    G.mirror.testBit ((1001-j % 1001) % 1001) = true
  valid : ∀ add h, h < 1001 → stripCheck G add h = true
  three : ∀ j ∈ A, j % 3 = 0 ∨ j % 3 = 2
  five : ∀ j ∈ A, j % 5 = 3 ∨ j % 5 = 4

lemma repeat_bit {p u d : ℕ} (hu : u < 1001) (hd : d < 1001)
    (he : p.testBit ((d+u) % 1001) = true) :
    ((p ||| (p <<< 1001)) >>> d).testBit u = true := by
  rw [Nat.testBit_shiftRight,Nat.testBit_or,Bool.or_eq_true]
  by_cases h : d+u < 1001
  · left
    rwa [Nat.mod_eq_of_lt h] at he
  · right
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨by omega,by rwa [show (d+u) % 1001 = d+u-1001 by omega] at he⟩

lemma lane_bit {G : Guide} {A : Finset ℕ} {a b h : ℕ} {add : Bool}
    (H : Routes A G) (ha : a ∈ A) (hb : b ∈ A) (hs : segment add h a b) :
    (lane G add (h % 1001)).testBit (a % 1001) = true := by
  obtain ⟨hw,_⟩ := H.has _ ha
  obtain ⟨hx,hy⟩ := H.has _ hb
  rw [lane,Nat.testBit_and,Bool.and_eq_true]
  refine ⟨hw,?_⟩
  cases add
  · simp only [Bool.false_eq_true,↓reduceIte]
    apply repeat_bit (by omega) (by omega)
    simp [segment] at hs
    rwa [show (h % 1001 + a % 1001) % 1001 = b % 1001 by omega]
  · simp only [↓reduceIte]
    apply repeat_bit (by omega) (by omega)
    simp [segment] at hs
    rwa [show ((1001-h % 1001) % 1001 + a % 1001) % 1001 =
      (1001-b % 1001) % 1001 by omega]

def branch (G : Guide) (f : ℕ → ℕ → Bool) (add : Bool) (h c v : ℕ) : Bool :=
  let t := mate add h 15 v
  if (c = 1 ∨ v % 3 = c) ∧ (t % 3 = 0 ∨ t % 3 = 2) ∧ (t % 5 = 3 ∨ t % 5 = 4) then
    let pack := G.casesAt add (h % 1001)
    sweep (fun u z => f (4*u + axis v) (4*z + axis t)) pack.n pack.code
  else true

def visit (G : Guide) (add : Bool) (h c : ℕ) (f : ℕ → ℕ → Bool) : Bool :=
  branch G f add h c 3 && branch G f add h c 9 &&
    branch G f add h c 8 && branch G f add h c 14

lemma visit_ok {G : Guide} {A : Finset ℕ} {a b h c : ℕ} {add : Bool} {f : ℕ → ℕ → Bool}
    (H : Routes A G) (ha : a ∈ A) (hb : b ∈ A) (hs : segment add h a b)
    (hc : c=1 ∨ a % 3 = c) (hcheck : visit G add h c f = true) :
    f (address G (a % 15015)) (address G (b % 15015)) = true := by
  have hm := H.valid add (h % 1001) (by omega)
  have hl := lane_bit H ha hb hs
  simp only [stripCheck,beq_iff_eq] at hm
  have hz := congrArg (fun x : ℕ => x.testBit (a % 1001)) hm
  simp only [Nat.testBit_and,hl,Bool.true_and] at hz
  have h3 := H.three _ ha
  have h5 := H.five _ ha
  have b3 := H.three _ hb
  have b5 := H.five _ hb
  have ht : branch G f add h c (a % 15) = true := by
    simp only [visit,Bool.and_eq_true] at hcheck
    rcases show a % 15 = 3 ∨ a % 15 = 9 ∨ a % 15 = 8 ∨ a % 15 = 14 by omega with e|e|e|e <;>
      rw [e] <;> first | exact hcheck.1.1.1 | exact hcheck.1.1.2 | exact hcheck.1.2 | exact hcheck.2
  simp only [branch,mate_15 hs] at ht
  rw [ite_eq_left (by omega)] at ht
  have e := sweep_ok ht hz
  simp only [mate_1001 hs] at e
  unfold address
  rw [show a % 15015 % 1001 = a % 1001 by omega,
      show a % 15015 % 15 = a % 15 by omega,
      show b % 15015 % 1001 = b % 1001 by omega,
      show b % 15015 % 15 = b % 15 by omega]
  exact e

end DN32
end

section
namespace DN32
structure Rack (L : Book) (lo hi : ℕ) where
  table : Ledger
  batch : Totals
  values : collects table lo hi batch
  valid : through (fun i => eligible L (table i) = true) lo hi

def makeRack (L : Book) (i cnt : ℕ) (D : Ledger) (m : {t : Totals // t = collect D cnt i})
    (h : scan (fun j => eligible L (D j)) cnt i = true) : Rack L i (i+cnt) :=
  ⟨D,m.val,by rw [m.property]; exact collect_ok _ _ _,scan_ok h⟩

def binding {L : Book} {lo mid hi : ℕ} (a : Rack L lo mid) (b : Rack L mid hi) :
    Rack L lo hi where
  table i := if i < mid then a.table i else b.table i
  batch := merge a.batch b.batch
  values := by
    refine ⟨a.values.1.merge b.values.1,?_⟩
    intro i hi hj
    dsimp only
    by_cases h : i < mid
    · rw [ite_eq_left h]
      exact (a.values.2 _ hi h).extend b.values.1
    rw [ite_eq_right h,merge_comm]
    exact (b.values.2 _ (by omega) hj).extend a.values.1
  valid := by
    intro i hi hj
    by_cases h : i < mid
    · rw [ite_eq_left h]
      exact a.valid _ hi h
    rw [ite_eq_right h]
    exact b.valid _ (by omega) hj

def shelfPair (k : ℕ) (a b : Book) : Book := fun i => if i < k then a i else b i

def single (a : Shelf) : Book := fun _ => a

def settle (L : Book) : Book
  | 0 => L 0
  | i+1 => L i.succ

def fixLedger (D : Ledger) : Ledger
  | 0 => D 0
  | i+1 => D i.succ

lemma fixLedger_eq (D : Ledger) : fixLedger D = D := by
  funext i
  cases i <;> rfl

def scales (L : Book) : ℕ → ℕ → ℕ
  | 0,i => (L i).wt.val
  | d+1,i => scales L d i * scales L d (i+2^d)

lemma scales_eq (L : Book) (d i : ℕ) : scales L d i = pageWeight L i (2^d) := by
  induction d generalizing i with
  | zero => simp [scales,pageWeight]
  | succ d ih =>
    rw [scales,pow_succ,mul_two,pageWeight_parts,ih,ih]

def crop (L : Book) := scales L 10 0 * scales L 8 1024

lemma crop_total (L : Book) : crop L = pageWeight L 0 1280 := by
  rw [crop,scales_eq,scales_eq]
  exact (pageWeight_parts L 0 1024 256).symm
end DN32
end
