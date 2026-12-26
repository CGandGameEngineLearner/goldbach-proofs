import Conjectures.TriangleLogSaving.Oy01.AuxGeom
import Conjectures.TriangleLogSaving.Oy01.AuxCenter
import Conjectures.TriangleLogSaving.Oy01.Base
namespace OY1
open Finset PairErasure

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private lemma fails {A : Finset (Finset ℕ)} {m d : ℕ → ℝ} (hp : Pos m)
    (nz : ∃ i ∈ I, lin d i ≠ 0)
    (h : ∀ U ∈ A, obs U m = 0 ∨ obs U d = 0) : ¬ OY1.inj pos A := by
  obtain ⟨i,_,nz⟩ := nz
  obtain ⟨u,hu,hz⟩ := OWaux.scaleCenter m d hp
  intro hin
  have eq : OWaux.eqD (fun x => u x + d x) (fun x => u x - d x) := by
    apply hin
    · intro x hx
      linarith [(abs_lt.mp (hu x hx)).1]
    · intro x hx
      exact sub_pos.mpr (abs_lt.mp (hu x hx)).2
    intro U hU
    change obs U (fun x => u x + d x) ^ 2 = obs U (fun x => u x - d x) ^ 2
    rw [obs_plus,obs_minus]
    rcases h U hU with e|e
    · rw [hz U e]
      ring
    · rw [e,add_zero,sub_zero]
  have e := OWaux.sameObs eq (row i)
  rw [obs_plus,obs_minus] at e
  apply nz
  change obs (row i) d = 0
  linarith
private def packed (k : ℕ) : ℕ :=
  if k = 9 then 0x22ee83812731d117d78e791fb6348b1ed5d384bab29ca04515871871eb150771bb214eb06c998d55bff88e4515358e5115c685e2a800002d002676ee32bba8f98945a5cd0d68cbce4d99d7eebadd75cfc1ca7d9daea3f09895358e629e7275864974fe58f08687187248549681276000008000022391498c0716493293667696d0278e792aa401a56fd600000853ac1d117d8bba0e244748a3901d384bc0f679eb1505e87595358e4bff6aaca72aa9006bba8f9c3de9dc6ec871871b26639d6191445718b1ed59daea7eebade39e4800002045153e358614eb0bbbbba6251697ed8d8a79c556ffe23914ab29c99cfe468b01dd117d7ed8d17a1d668cbce5cd0d8127320000093667628a3154d6396a40b771bb22ee83ab29c9b26636deadeaa40174e12d692fe4bff6955bffaeea3e75864629e711b82a41bf60f8d616d53ada32f368b01d8eb43676ba9df427800002244747d28b5f67239734368bb907f116ebf9c28a28c6625167eebae0451580ee965fb632661de6bafd6deadf03d9eab29c9688de9afc1670f7a823b856a40b673f91d079d67bdda01ff59f5d91558d76f959efc35180000290c4778740a57aad45f47228a31ac40bf0f03cab28ca000008c5baad407775d9deda50e614d21692fe63bf7a030b0 else
  if k = 8 then 0x2cb515788a7d34aeb9333121dd6183926df1b65ac9c5d9bb036cccf236b1c3a5145c94e45353596f2ffc5aebd4d8e9610f3a85e2a80000231fe64666127bc325bc9ed60c48a7cee2b2b2a9913f624306eadd2290d85343cf94d8e96b80c651fcf679371436ba6cccf1d4ff85c5d960000080000316baf98c83e9b8dbacaca98248693331290d01974e7e0000072539134aebb2d456e667cb2246df1b65cbc30a36b1c5e87594d8e973806ab2717a434067bc32af2518e94516cccf14d4d6947f3d843ce83926e90d859913f64ccc48000019bb031522e1c94e4d96f796f27ba3a26dae0315bcbff16bafac9c5d9cdf1986c9134aeb8775857a1d6a7cee160c48788a7e00000acaca9dbcfa5363a5a2c613a5146cb515ac9c5d4d4d68ac02290d017c6d967db7a7380696f2ff9ef0ca51fcf6b80c5046324f48a4548b89034529f3b8986c914fba6a436164b9f2800002e667c7dc6163f9975831222c15d7b77e31139876f3e96f27b9913f59bb038488228e89b599c35548c78ac0232f0c2ac9c5d61600915c8abc9465f7689a2c616737c49ea27b92b9da1de2a6fdd5488cd737655cc121800001a03d0531512ae8a93bc2addbcfaace7a6337c18b098600000d30d09b52575f7a06db7c23413fe7db7a7a6cfd86dc2 else
  if k = 4 then 0x1cc6dd8233e63392379e251f730780350dff2bd783d161c69b861db1ee80492739e117fc8a593215efb6d8c661f0bb838c21e92d2800002088fe8f1111f1cf88cbee6366567266a9d69b478e595f1864695789cd0478e153a1f0bb82889df5dd989532a2852a861db213cce87572600000800001b63197bc5a5c3dc175a6d23354679e251ea1057d8dfe00000845ff233923731b75c3bbc7322d5ff2bd71eac9ee80485b4ba1f0bb7ddc09e0f457a8415f1cf875eb5a49ce7861db22964c7d77660e30880350dcd04778e595e78948000021c69b96a87a117fc6d8ada32fb978a8de0a227857bedb6319783d1610e9776acda339237dcc1e16d2e7266aa366568233e60000075a6d20e79c87c2ee09c8192739dcc6dd783d162964c7b0cc9ea1057fcaf5ccaba7ddc0a15efb7c73e1f5dd982889e2d64a86d75e5aa1e797779c99aa76acda24dbc73411de7648800001c3bbc805025ed3fb8d995a02d33812969c8994839e7232fb978e5961c69b7ed699e2a378101763b6877b0cc9c7ab2783d161bd147e14b1d7ad6894e5209c81843a5e5d4e76d73361a70c78874e20add81b7d629bc58000022a54a8bb2a1d8da58cbc360e79c7846460ef5781976e000006a32ea2bc7387f6a5da75291d505ccaba7e7f962213e else
  0x2125277dee05edad98756320847f7b502612bf7740785e99a178a9d2153e47639bdeac1c8065da3584d89c6462fe1f908fd9d9f5e800001a4ed278c1b1bdc0a6cb735b2a0c9357d1fe68a85997e1b176759e524d2339045aa2fe1f8a253dd76b16fb7a210cbe78a9d1d41cc846dfe000008000022719178f9466b15d7f9a299d322875631ca7b3728116000007ab071edad984949e1cf94852c5612bf76fba5a153e489828a2fe1f96c4b9d01e1729ecdbdc0a7bcd09d8e6f78a9d20197675dac6423f67b50264d23385997e1d58c800001e99a18a61b1eac1c7509e9b2dcd7b92062894f8d6136271917407861c1af904861edad98211fe260a29357d1b2a0c7dee06000007f9a29e4e8a8bf87e35fbb7639be12527740786019768af8d1ca7b384afde62cde96c4ba3584d6f7029d76b18a253e3c3d6946d1e2986c8c5ce24d5f4904862137269348ce1f3aa8000021cf9480ee7e118456ca831c4f337f8951da130793a29b2dcd85997de99a18076b1ee481a3d3fda8ebd8af8d1bee96740786299387662c9ef34278548a35fbb8706bdcf9dd975e85ebfb278a1ae2dcbf8572dd7acd3800001a632c7a9511f8abb8e6dd5e4e8a738f0d8693f6d3cde000008acb1989b557e5b2dc23567f924662cde8c9da5e601e

private def digitY (k x : ℕ) : ℤ := (((packed k >>> (22*x)) % 4194304 : ℕ) : ℤ) - 2097152
private def evalY (k b : ℕ) : ℤ :=
  ((List.range 171).map fun x => if b.testBit x then -digitY k x else digitY k x).sum
private noncomputable def dirY (k x : ℕ) : ℝ := (digitY k x : ℝ)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private lemma readY (k b : ℕ) : obs (F.paint b) (dirY k) = (evalY k b : ℝ) := by
  unfold obs evalY
  rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range,Int.cast_sum]
  apply sum_congr (show D = range 171 from rfl)
  intro x hx
  have h : x ∈ F.D := hx
  simp only [F.paint,mem_filter,and_iff_right h,dirY,apply_ite Int.cast,Int.cast_neg]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
private lemma rawY : ∀ k ∈ ({3,4,7,8,9,11} : Finset ℕ),
    evalY k (PairErasure.code 31) ≠ 0 ∧
    (∀ i ∈ I, i ≠ 31 → i ≠ 124 → i ≠ 164 → evalY k (PairErasure.code i) = 0) ∧
    (∀ a ∈ range 2, evalY k (F.word k a) = 0) ∧
    (∀ j ∈ allIds, evalY k (smallCode j) = 0) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma negative {k : ℕ} {q : State} (hk : k ∈ stages) (hq : q ∈ stocks)
    (n : ¬ (k = 2 ∨ k = 5)) : ¬ inj pos (M ∪ (F.couple k ∪ dry q)) := by
  have ks : k ∈ ({3,4,7,8,9,11} : Finset ℕ) := by
    exact (show ∀ u ∈ stages, ¬ (u = 2 ∨ u = 5) →
      u ∈ ({3,4,7,8,9,11} : Finset ℕ) by decide +kernel) k hk n
  obtain ⟨nz,off,active,dryOff⟩ := rawY k ks
  obtain ⟨m,hp,hm⟩ := OWaux.triBalFixed
  have nz' : lin (dirY k) 31 ≠ 0 := by
    change obs (F.paint (PairErasure.code 31)) (dirY k) ≠ 0
    rw [readY]
    exact_mod_cast nz
  apply fails hp (d := dirY k) ⟨31,by decide +kernel,nz'⟩
  · intro U hu
    rcases mem_union.mp hu with u|u
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp u
      by_cases e : i ∈ ({31,124,164} : Finset ℕ)
      · left
        apply hm
        simp only [mem_insert,mem_singleton] at e ⊢
        exact e.imp (congrArg row) (Or.imp (congrArg row) (congrArg row))
      · right
        simp only [mem_insert,mem_singleton,not_or] at e
        change obs (F.paint (PairErasure.code i)) (dirY k) = 0
        rw [readY,off i hi e.1 e.2.1 e.2.2,Int.cast_zero]
    · right
      rcases mem_union.mp u with v|v
      · obtain ⟨a,ha,rfl⟩ := mem_image.mp v
        rw [F.showrow,readY,active a ha,Int.cast_zero]
      · obtain ⟨j,hj,rfl⟩ := mem_image.mp v
        rw [tile,readY,dryOff j (ids_sub hq hj),Int.cast_zero]

end OY1
