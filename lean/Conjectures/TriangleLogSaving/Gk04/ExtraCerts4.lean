import Mathlib
import Conjectures.TriangleLogSaving.Gk04.CertChecker
import Conjectures.TriangleLogSaving.Gk04.Targets

namespace Gk04

def ex_p63_k0_0 : List ExtraCert := [
⟨63,0x121004000,0x948f8e8d8c88868584807f7e7c77767573706e6a6664615e5d5b,[],[(44,[(18,-1)])],2,[44],[[(44,1),(47,1),(54,1),(57,1),(59,1),(65,1)]]⟩,
⟨63,0x121020000,0x908f8e8c8b888785838281807f7c787776736e696765646261605b,[],[(47,[(25,1)])],2,[47],[[(47,1),(50,1),(54,1),(57,1),(59,1),(65,1)]]⟩,
⟨63,0x121024000,0x938f8d8c8b88868584807f7e7c777573706e6664635e5d5b,[],[(44,[(23,-1)])],2,[44],[[(44,1),(50,1),(54,1),(57,1),(59,1),(65,1)]]⟩,
⟨63,0x40000020004,0xbeaf96908b8887847f7e7d7c7b787672706f6d6c64635e5d5b5a,[],[(11,[(-16,1)])],2,[11],[[(11,1),(51,1),(66,1),(71,1),(81,1),(96,1)]]⟩,
⟨63,0x40100020000,0xaf9592908c8b8a8887857f7e7c7b78777673726d6c6964635e5d5b5a5554,[],[(26,[(24,1)])],2,[26],[[(26,1),(51,1),(66,1),(81,1),(86,1),(96,1)]]⟩,
⟨63,0x40100020804,0xa98b8a858482807f7e7b787776736e6c6964,[],[(26,[(-7,1)])],2,[26],[[(26,1),(35,1),(50,1),(66,1),(71,1),(81,1)]]⟩
]
theorem ex_p63_k0_0_ok : ex_p63_k0_0.all checkExtraCert = true := by rfl
theorem ex_p63_k0_0_map : ex_p63_k0_0.map (fun c => (c.hs, c.pMask)) = [(63,0x121004000),(63,0x121020000),(63,0x121024000),(63,0x40000020004),(63,0x40100020000),(63,0x40100020804)] := by rfl
theorem ex_p63_k0_0_k0 : ex_p63_k0_0.all (fun c => c.fBits.isEmpty) = true := by rfl
def ex_p63_k0_1 : List ExtraCert := [
⟨63,0x100001004200,0x948f8b86858483807c7b7a777574716d6b6a676562615e5d58,[],[(30,[(-9,1)])],2,[30],[[(30,1),(35,1),(50,1),(66,1),(71,1),(86,1)]]⟩,
⟨63,0x100121000000,0x9594938d8b8986858483807f7c7a757473706c6b6a62605e5c5b,[],[(54,[(15,1)])],2,[54],[[(54,1),(57,1),(59,1),(65,1),(74,1),(77,1)]]⟩,
⟨63,0x100121020000,0x908f888786838281807f7c787473706e6b696762605b5958555452,[],[(47,[(25,1)])],2,[47],[[(47,1),(50,1),(54,1),(57,1),(59,1),(65,1),(74,1),(77,1)]]⟩,
⟨63,0x800001004000,0x8f8d86858483807f7e7d7c76757471706d6a68676665645f5d5b595552514f,[],[(29,[(25,1)])],2,[29],[[(29,1),(39,1),(72,1),(95,1)]]⟩,
⟨63,0x800001004004,0x8381807f7e7d7c7a7876737271706d6a69686765645f5e5a55514f,[],[(17,[(15,1)])],2,[17],[[(17,1),(29,1),(39,1),(50,1),(72,1),(95,1)]]⟩,
⟨63,0x800001004800,0x85838281807f7e7d7c7b7674737271706d6a686664635f5b5a5958524e4c,[],[(26,[(15,1)])],2,[26],[[(26,1),(29,1),(39,1),(59,1),(72,1),(95,1)]]⟩
]
theorem ex_p63_k0_1_ok : ex_p63_k0_1.all checkExtraCert = true := by rfl
theorem ex_p63_k0_1_map : ex_p63_k0_1.map (fun c => (c.hs, c.pMask)) = [(63,0x100001004200),(63,0x100121000000),(63,0x100121020000),(63,0x800001004000),(63,0x800001004004),(63,0x800001004800)] := by rfl
theorem ex_p63_k0_1_k0 : ex_p63_k0_1.all (fun c => c.fBits.isEmpty) = true := by rfl
def ex_p63_k0_2 : List ExtraCert := [
⟨63,0x800001004804,0x91858381807d7b7876737271706d6a6968675f5e5b5a58514f,[],[(17,[(3,1)])],2,[17],[[(17,1),(26,1),(29,1),(39,1),(50,1),(59,1),(72,1),(95,1)]]⟩,
⟨63,0x800001024000,0x8e8884838281807f7e7d7c76757471706d686766645f5d5b595552514f,[],[(29,[(18,1)])],2,[29],[[(29,1),(32,1),(39,1),(65,1),(72,1),(95,1)]]⟩,
⟨63,0x800001024800,0x888785848382807f7e7d7c7b7674727170686664635f5a5855524e4c,[],[(26,[(-15,-1)])],2,[26],[[(26,1),(29,1),(32,1),(39,1),(59,1),(65,1),(72,1),(95,1)]]⟩,
⟨63,0x800121000000,0x8f8d8c8b89868583807f7d7c7a7671706d68676564605f5c5b,[],[(54,[(15,-1)])],2,[54],[[(54,1),(57,1),(59,1),(65,1),(77,1),(80,1)]]⟩,
⟨63,0x800121004200,0x868583807f7d7c7a777671706d6b6864615f5b585655514f4d4c,[],[(39,[(15,1)])],2,[39],[[(39,1),(44,1),(57,1),(80,1)]]⟩,
⟨63,0x840100020004,0x8381807f7d7c7876737271706d69686764635f5e5a5855544f,[],[(26,[(19,-1)])],2,[26],[[(26,1),(66,1),(81,1),(86,1)]]⟩
]
theorem ex_p63_k0_2_ok : ex_p63_k0_2.all checkExtraCert = true := by rfl
theorem ex_p63_k0_2_map : ex_p63_k0_2.map (fun c => (c.hs, c.pMask)) = [(63,0x800001004804),(63,0x800001024000),(63,0x800001024800),(63,0x800121000000),(63,0x800121004200),(63,0x840100020004)] := by rfl
theorem ex_p63_k0_2_k0 : ex_p63_k0_2.all (fun c => c.fBits.isEmpty) = true := by rfl
def ex_p63_k0_3 : List ExtraCert := [
⟨63,0x840100020804,0x8b888583807f7d7b7876737169686764635f5e5a58544f,[],[(26,[(-12,-1)])],2,[26],[[(26,1),(35,1),(50,1),(66,1),(81,1),(86,1)]]⟩,
⟨63,0x900001004000,0x8e88868483807f7e7d7c7a76757471706d686766645f5d5b595552514f,[],[(29,[(18,-1)])],2,[29],[[(29,1),(39,1),(59,1),(72,1),(92,1),(95,1)]]⟩,
⟨63,0x900001004004,0x86858381807f7e7d7a78767372716d6968645f5e5b,[],[(17,[(3,1)])],2,[17],[[(17,1),(29,1),(39,1),(50,1),(59,1),(72,1),(92,1),(95,1)]]⟩,
⟨63,0x900001004800,0x8985838281807d7c7b7a747372716d6a686764635f5c5b5a594f4e4c,[],[(26,[(25,1)])],2,[26],[[(26,1),(29,1),(39,1),(72,1),(92,1),(95,1)]]⟩,
⟨63,0x900001004804,0x8381807f7e7d7c7b7a78767372717069685f5e5b,[],[(17,[(15,1)])],2,[17],[[(17,1),(26,1),(29,1),(39,1),(50,1),(72,1),(92,1),(95,1)]]⟩,
⟨63,0x900001024000,0x8f86858483807f7e7d7c757471706d6a686766645f5d595552514f,[],[(29,[(25,1)])],2,[29],[[(29,1),(32,1),(39,1),(59,1),(65,1),(72,1),(92,1),(95,1)]]⟩
]
theorem ex_p63_k0_3_ok : ex_p63_k0_3.all checkExtraCert = true := by rfl
theorem ex_p63_k0_3_map : ex_p63_k0_3.map (fun c => (c.hs, c.pMask)) = [(63,0x840100020804),(63,0x900001004000),(63,0x900001004004),(63,0x900001004800),(63,0x900001004804),(63,0x900001024000)] := by rfl
theorem ex_p63_k0_3_k0 : ex_p63_k0_3.all (fun c => c.fBits.isEmpty) = true := by rfl
def ex_p63_k0_4 : List ExtraCert := [
⟨63,0x900001024800,0xac89888381807d7c7b74737271706a686764635f5a55524f4e4c,[],[(26,[(18,1)])],2,[26],[[(26,1),(29,1),(32,1),(39,1),(65,1),(72,1),(92,1),(95,1)]]⟩,
⟨63,0x900121000000,0x8f8e8d8c89888685807f7d7c7a71706d6867645f5e5c5b,[],[(54,[(10,1)])],2,[54],[[(54,1),(57,1),(59,1),(65,1),(74,1),(80,1)]]⟩,
⟨63,0x40140120020000,0x8886858482817f7e7876757372,[],[(47,[(18,-1)])],2,[47],[[(47,1),(72,1),(77,1),(87,1)]]⟩
]
theorem ex_p63_k0_4_ok : ex_p63_k0_4.all checkExtraCert = true := by rfl
theorem ex_p63_k0_4_map : ex_p63_k0_4.map (fun c => (c.hs, c.pMask)) = [(63,0x900001024800),(63,0x900121000000),(63,0x40140120020000)] := by rfl
theorem ex_p63_k0_4_k0 : ex_p63_k0_4.all (fun c => c.fBits.isEmpty) = true := by rfl
def ex_p63_k0 : List ExtraCert := ex_p63_k0_0 ++ ex_p63_k0_1 ++ ex_p63_k0_2 ++ ex_p63_k0_3 ++ ex_p63_k0_4
theorem ex_p63_k0_ok : ex_p63_k0.all checkExtraCert = true := by
  unfold ex_p63_k0; simp only [List.all_append, Bool.and_eq_true, ex_p63_k0_0_ok, ex_p63_k0_1_ok, ex_p63_k0_2_ok, ex_p63_k0_3_ok, ex_p63_k0_4_ok, and_self]
theorem ex_p63_k0_map : ex_p63_k0.map (fun c => (c.hs, c.pMask)) = (extraK0ByS (63)).map (fun m => ((63 : Int), m)) := by
  unfold ex_p63_k0; simp only [List.map_append, ex_p63_k0_0_map, ex_p63_k0_1_map, ex_p63_k0_2_map, ex_p63_k0_3_map, ex_p63_k0_4_map]; rfl
theorem ex_p63_k0_k0 : ex_p63_k0.all (fun c => c.fBits.isEmpty) = true := by
  unfold ex_p63_k0; simp only [List.all_append, Bool.and_eq_true, ex_p63_k0_0_k0, ex_p63_k0_1_k0, ex_p63_k0_2_k0, ex_p63_k0_3_k0, ex_p63_k0_4_k0, and_self]
def ex_p63_kp_0 : List ExtraCert := [
⟨63,0x121000000,0x9694928f8e8d8c8988868583807f7c7a7773706e6c6a67656462605e5c5b,[39],[(54,[(28,-1)])],2,[54,39],[[(54,1),(57,1),(59,1),(65,1)],[(39,1),(44,1),(47,1),(72,1),(77,1),(80,1)]]⟩
]
theorem ex_p63_kp_0_ok : ex_p63_kp_0.all checkExtraCert = true := by rfl
theorem ex_p63_kp_0_map : ex_p63_kp_0.map (fun c => (c.hs, c.pMask)) = [(63,0x121000000)] := by rfl
def ex_p63_kp : List ExtraCert := ex_p63_kp_0
theorem ex_p63_kp_ok : ex_p63_kp.all checkExtraCert = true := by
  exact ex_p63_kp_0_ok
theorem ex_p63_kp_map : ex_p63_kp.map (fun c => (c.hs, c.pMask)) = (extraKposByS (63)).map (fun m => ((63 : Int), m)) := by
  exact ex_p63_kp_0_map

def ex_p65_k0_0 : List ExtraCert := [
⟨65,0x40000008001,0x91908d8a888584827f7e7c7b7876757372706f6d6c6463605e5d5b5a5451,[],[(2,[(14,1)])],2,[2],[[(2,1),(17,1),(21,1),(29,1),(44,1),(51,1),(59,1),(71,1),(86,1),(105,1)]]⟩,
⟨65,0x40040208000,0xa599979493918d8a8584827f7c7b787675726f6d6c6966635d5b5a5554,[],[(50,[(14,-1)])],2,[50],[[(50,1),(51,1),(65,1),(66,1),(71,1),(72,1)]]⟩,
⟨65,0x8000040208000,0xa59794908d8b85827f7e7c7b7573726f6d696663605e5b5a5754,[],[(44,[(-1,1)])],2,[44],[[(44,1),(50,1),(65,1),(66,1),(72,1),(87,1)]]⟩,
⟨65,0x40000040200200,0xac9391908a888482817c7b78767573726c6a67605d5a585554514f4e,[],[(11,[(-19,1)])],2,[11],[[(11,1),(32,1),(51,1),(65,1),(72,1),(77,1),(105,1),(117,1)]]⟩
]
theorem ex_p65_k0_0_ok : ex_p65_k0_0.all checkExtraCert = true := by rfl
theorem ex_p65_k0_0_map : ex_p65_k0_0.map (fun c => (c.hs, c.pMask)) = [(65,0x40000008001),(65,0x40040208000),(65,0x8000040208000),(65,0x40000040200200)] := by rfl
theorem ex_p65_k0_0_k0 : ex_p65_k0_0.all (fun c => c.fBits.isEmpty) = true := by rfl
def ex_p65_k0 : List ExtraCert := ex_p65_k0_0
theorem ex_p65_k0_ok : ex_p65_k0.all checkExtraCert = true := by
  exact ex_p65_k0_0_ok
theorem ex_p65_k0_map : ex_p65_k0.map (fun c => (c.hs, c.pMask)) = (extraK0ByS (65)).map (fun m => ((65 : Int), m)) := by
  exact ex_p65_k0_0_map
theorem ex_p65_k0_k0 : ex_p65_k0.all (fun c => c.fBits.isEmpty) = true := by
  exact ex_p65_k0_0_k0
def ex_p65_kp : List ExtraCert := []
theorem ex_p65_kp_ok : ex_p65_kp.all checkExtraCert = true := by
  rfl
theorem ex_p65_kp_map : ex_p65_kp.map (fun c => (c.hs, c.pMask)) = (extraKposByS (65)).map (fun m => ((65 : Int), m)) := by
  rfl

def ex_p66_k0_0 : List ExtraCert := [
⟨66,0x420c000,0x939291908f8e8b888786838281807f7d7c73706b6a,[],[(29,[(16,-1)])],2,[29],[[(29,1),(30,1),(35,1),(71,1),(72,1),(77,1)]]⟩,
⟨66,0x20008800,0x93908f8e8d8c8b88858483807f7e7c7a7671706f6e6d6a,[],[(35,[(28,1)])],2,[35],[[(35,1),(39,1),(57,1),(71,1)]]⟩,
⟨66,0x60008800,0x91908f8e8b8a878584827f7e7c7b767571706f6c6a69605e5d,[],[(35,[(20,1)])],2,[35],[[(35,1),(39,1),(54,1),(57,1),(71,1),(72,1)]]⟩,
⟨66,0x100004008000,0x938e8b8988868382807f7d7c7a76757473706d6b6a,[],[(39,[(24,1)])],2,[39],[[(39,1),(50,1),(57,1),(86,1)]]⟩,
⟨66,0x100004008020,0x8e89868583807e7c7a78767473706d6b6a,[],[(29,[(6,-1)])],2,[29],[[(29,1),(39,1),(47,1),(50,1),(57,1),(86,1)]]⟩,
⟨66,0x100024008800,0x98908f88868584807f7e7c7674706f6d6b66625f5e5d5b565352514f,[],[(35,[(10,1)])],2,[35],[[(35,1),(39,1),(50,1),(57,1),(71,1),(86,1)]]⟩
]
theorem ex_p66_k0_0_ok : ex_p66_k0_0.all checkExtraCert = true := by rfl
theorem ex_p66_k0_0_map : ex_p66_k0_0.map (fun c => (c.hs, c.pMask)) = [(66,0x420c000),(66,0x20008800),(66,0x60008800),(66,0x100004008000),(66,0x100004008020),(66,0x100024008800)] := by rfl
theorem ex_p66_k0_0_k0 : ex_p66_k0_0.all (fun c => c.fBits.isEmpty) = true := by rfl
def ex_p66_k0_1 : List ExtraCert := [
⟨66,0x100044008000,0x93918e8b89888682807f7d7c7a74,[],[(39,[(10,-1)])],2,[39],[[(39,1),(50,1),(54,1),(57,1),(72,1),(86,1)]]⟩,
⟨66,0x100044008020,0x8d89868583807e7c7a78767473706d6a,[],[(29,[(14,1)])],2,[29],[[(29,1),(39,1),(47,1),(50,1),(54,1),(57,1),(72,1),(86,1)]]⟩,
⟨66,0x4000020008800,0x8885848382807f7e7d7c7a7673706f6e6d676665615d5c5b58,[],[(35,[(20,1)])],2,[35],[[(35,1),(39,1),(57,1),(71,1),(74,1),(92,1)]]⟩,
⟨66,0x4000060008800,0x8b88858483807f7e7d7c7a7673706f6e6b67615d5c5b58,[],[(35,[(20,1)])],2,[35],[[(35,1),(39,1),(54,1),(57,1),(71,1),(72,1),(74,1),(92,1)]]⟩
]
theorem ex_p66_k0_1_ok : ex_p66_k0_1.all checkExtraCert = true := by rfl
theorem ex_p66_k0_1_map : ex_p66_k0_1.map (fun c => (c.hs, c.pMask)) = [(66,0x100044008000),(66,0x100044008020),(66,0x4000020008800),(66,0x4000060008800)] := by rfl
theorem ex_p66_k0_1_k0 : ex_p66_k0_1.all (fun c => c.fBits.isEmpty) = true := by rfl
def ex_p66_k0 : List ExtraCert := ex_p66_k0_0 ++ ex_p66_k0_1
theorem ex_p66_k0_ok : ex_p66_k0.all checkExtraCert = true := by
  unfold ex_p66_k0; simp only [List.all_append, Bool.and_eq_true, ex_p66_k0_0_ok, ex_p66_k0_1_ok, and_self]
theorem ex_p66_k0_map : ex_p66_k0.map (fun c => (c.hs, c.pMask)) = (extraK0ByS (66)).map (fun m => ((66 : Int), m)) := by
  unfold ex_p66_k0; simp only [List.map_append, ex_p66_k0_0_map, ex_p66_k0_1_map]; rfl
theorem ex_p66_k0_k0 : ex_p66_k0.all (fun c => c.fBits.isEmpty) = true := by
  unfold ex_p66_k0; simp only [List.all_append, Bool.and_eq_true, ex_p66_k0_0_k0, ex_p66_k0_1_k0, and_self]
def ex_p66_kp : List ExtraCert := []
theorem ex_p66_kp_ok : ex_p66_kp.all checkExtraCert = true := by
  rfl
theorem ex_p66_kp_map : ex_p66_kp.map (fun c => (c.hs, c.pMask)) = (extraKposByS (66)).map (fun m => ((66 : Int), m)) := by
  rfl

def ex_p68_k0_0 : List ExtraCert := [
⟨68,0x8040001000000,0x9a969493918d8b878584817f7e7c7b7876756d6c6a696664636160,[],[(26,[(-7,1)])],2,[26],[[(26,1),(35,1),(71,1),(72,1),(81,1),(117,1)]]⟩
]
theorem ex_p68_k0_0_ok : ex_p68_k0_0.all checkExtraCert = true := by rfl
theorem ex_p68_k0_0_map : ex_p68_k0_0.map (fun c => (c.hs, c.pMask)) = [(68,0x8040001000000)] := by rfl
theorem ex_p68_k0_0_k0 : ex_p68_k0_0.all (fun c => c.fBits.isEmpty) = true := by rfl
def ex_p68_k0 : List ExtraCert := ex_p68_k0_0
theorem ex_p68_k0_ok : ex_p68_k0.all checkExtraCert = true := by
  exact ex_p68_k0_0_ok
theorem ex_p68_k0_map : ex_p68_k0.map (fun c => (c.hs, c.pMask)) = (extraK0ByS (68)).map (fun m => ((68 : Int), m)) := by
  exact ex_p68_k0_0_map
theorem ex_p68_k0_k0 : ex_p68_k0.all (fun c => c.fBits.isEmpty) = true := by
  exact ex_p68_k0_0_k0
def ex_p68_kp : List ExtraCert := []
theorem ex_p68_kp_ok : ex_p68_kp.all checkExtraCert = true := by
  rfl
theorem ex_p68_kp_map : ex_p68_kp.map (fun c => (c.hs, c.pMask)) = (extraKposByS (68)).map (fun m => ((68 : Int), m)) := by
  rfl

def ex_p71_k0_0 : List ExtraCert := [
⟨71,0x8000200201,0xbbb2a99a999493918e8b8a88857f787673706f6c6a63615d57,[],[(29,[(8,-1)]),(14,[(-16,-1)])],2,[14],[[(14,1),(35,1),(44,1),(66,1),(87,1),(96,1)]]⟩,
⟨71,0x8001208000,0xa59997918b8885827f787572706f,[],[(81,[(5,-1),(8,1),(14,-1),(20,1)]),(72,[(8,1),(14,-2)]),(50,[(11,1),(14,-1)]),(44,[(11,-1),(20,1)]),(29,[(11,1)]),(51,[(21,-1)]),(59,[(26,-1)])],2,[51],[[(51,1),(57,1),(59,1),(65,1),(66,1),(74,1)]]⟩,
⟨71,0x8001208201,0x7ed0c7c49a94918e8b8a88857f7b7673706c635d57,[],[(44,[(-25,1),(-1,1),(8,1),(14,-2)]),(50,[(-25,1),(14,-2)]),(14,[(14,1)]),(29,[(-1,-1)])],2,[50],[[(14,1),(35,1),(50,1),(51,1),(59,1),(72,1),(87,1),(96,1)]]⟩
]
theorem ex_p71_k0_0_ok : ex_p71_k0_0.all checkExtraCert = true := by rfl
theorem ex_p71_k0_0_map : ex_p71_k0_0.map (fun c => (c.hs, c.pMask)) = [(71,0x8000200201),(71,0x8001208000),(71,0x8001208201)] := by rfl
theorem ex_p71_k0_0_k0 : ex_p71_k0_0.all (fun c => c.fBits.isEmpty) = true := by rfl
def ex_p71_k0 : List ExtraCert := ex_p71_k0_0
theorem ex_p71_k0_ok : ex_p71_k0.all checkExtraCert = true := by
  exact ex_p71_k0_0_ok
theorem ex_p71_k0_map : ex_p71_k0.map (fun c => (c.hs, c.pMask)) = (extraK0ByS (71)).map (fun m => ((71 : Int), m)) := by
  exact ex_p71_k0_0_map
theorem ex_p71_k0_k0 : ex_p71_k0.all (fun c => c.fBits.isEmpty) = true := by
  exact ex_p71_k0_0_k0
def ex_p71_kp : List ExtraCert := []
theorem ex_p71_kp_ok : ex_p71_kp.all checkExtraCert = true := by
  rfl
theorem ex_p71_kp_map : ex_p71_kp.map (fun c => (c.hs, c.pMask)) = (extraKposByS (71)).map (fun m => ((71 : Int), m)) := by
  rfl

def ex_p72_k0_0 : List ExtraCert := [
⟨72,0x800000021,0x8e8d8b8988868582807f7d7a7776757473716b6a6766656462615d58,[],[(21,[(-9,-1)])],2,[21],[[(21,1),(26,1),(51,1),(86,1)]]⟩,
⟨72,0x100800000021,0x8e8b86858483807f7d7c7a777574716f6d6a676562615e5d5b58,[],[(21,[(26,-1)])],2,[21],[[(21,1),(26,1),(51,1),(65,1),(86,1),(95,1)]]⟩
]
theorem ex_p72_k0_0_ok : ex_p72_k0_0.all checkExtraCert = true := by rfl
theorem ex_p72_k0_0_map : ex_p72_k0_0.map (fun c => (c.hs, c.pMask)) = [(72,0x800000021),(72,0x100800000021)] := by rfl
theorem ex_p72_k0_0_k0 : ex_p72_k0_0.all (fun c => c.fBits.isEmpty) = true := by rfl
def ex_p72_k0 : List ExtraCert := ex_p72_k0_0
theorem ex_p72_k0_ok : ex_p72_k0.all checkExtraCert = true := by
  exact ex_p72_k0_0_ok
theorem ex_p72_k0_map : ex_p72_k0.map (fun c => (c.hs, c.pMask)) = (extraK0ByS (72)).map (fun m => ((72 : Int), m)) := by
  exact ex_p72_k0_0_map
theorem ex_p72_k0_k0 : ex_p72_k0.all (fun c => c.fBits.isEmpty) = true := by
  exact ex_p72_k0_0_k0
def ex_p72_kp : List ExtraCert := []
theorem ex_p72_kp_ok : ex_p72_kp.all checkExtraCert = true := by
  rfl
theorem ex_p72_kp_map : ex_p72_kp.map (fun c => (c.hs, c.pMask)) = (extraKposByS (72)).map (fun m => ((72 : Int), m)) := by
  rfl

def ex_p75_k0_0 : List ExtraCert := [
⟨75,0x40100020020,0x928c8b8a88878582817f7e7c7b78767573726d6c6a69,[],[(35,[(33,1)])],2,[35],[[(35,1),(47,1),(50,1),(72,1),(77,1),(87,1)]]⟩,
⟨75,0x40100220000,0x9291908e8d8c8b8a89858482817f7e7b7a7672706d6c,[],[(47,[(26,1)])],2,[47],[[(47,1),(51,1),(66,1),(72,1),(77,1),(87,1)]]⟩,
⟨75,0x40100220020,0x928e8c8b8a888785817f7e7c7b78767372,[],[(35,[(24,1)])],2,[35],[[(35,1),(47,1),(50,1),(51,1),(66,1),(72,1),(77,1),(87,1)]]⟩,
⟨75,0x40900020000,0x979491908f8e8d8c8b8a8482817f7e7d7b7675736d6c,[],[(47,[(12,1)])],2,[47],[[(47,1),(65,1),(72,1),(77,1),(80,1),(87,1)]]⟩,
⟨75,0x40900220000,0x979291908f8e8d8b8a898482817f7e7b7a76706d6c,[],[(47,[(26,1)])],2,[47],[[(47,1),(51,1),(65,1),(66,1),(72,1),(77,1),(80,1),(87,1)]]⟩
]
theorem ex_p75_k0_0_ok : ex_p75_k0_0.all checkExtraCert = true := by rfl
theorem ex_p75_k0_0_map : ex_p75_k0_0.map (fun c => (c.hs, c.pMask)) = [(75,0x40100020020),(75,0x40100220000),(75,0x40100220020),(75,0x40900020000),(75,0x40900220000)] := by rfl
theorem ex_p75_k0_0_k0 : ex_p75_k0_0.all (fun c => c.fBits.isEmpty) = true := by rfl
def ex_p75_k0 : List ExtraCert := ex_p75_k0_0
theorem ex_p75_k0_ok : ex_p75_k0.all checkExtraCert = true := by
  exact ex_p75_k0_0_ok
theorem ex_p75_k0_map : ex_p75_k0.map (fun c => (c.hs, c.pMask)) = (extraK0ByS (75)).map (fun m => ((75 : Int), m)) := by
  exact ex_p75_k0_0_map
theorem ex_p75_k0_k0 : ex_p75_k0.all (fun c => c.fBits.isEmpty) = true := by
  exact ex_p75_k0_0_k0
def ex_p75_kp_0 : List ExtraCert := [
⟨75,0x40100020000,0x9e97949291908f8e8d8b8a848281807f7e7b75726d6c,[29],[(47,[(15,1)])],2,[29,47],[[(29,1),(44,1),(54,1),(80,1),(95,1),(105,1)],[(47,1),(72,1),(77,1),(87,1)]]⟩
]
theorem ex_p75_kp_0_ok : ex_p75_kp_0.all checkExtraCert = true := by rfl
theorem ex_p75_kp_0_map : ex_p75_kp_0.map (fun c => (c.hs, c.pMask)) = [(75,0x40100020000)] := by rfl
def ex_p75_kp : List ExtraCert := ex_p75_kp_0
theorem ex_p75_kp_ok : ex_p75_kp.all checkExtraCert = true := by
  exact ex_p75_kp_0_ok
theorem ex_p75_kp_map : ex_p75_kp.map (fun c => (c.hs, c.pMask)) = (extraKposByS (75)).map (fun m => ((75 : Int), m)) := by
  exact ex_p75_kp_0_map

def ex_p77_k0_0 : List ExtraCert := [
⟨77,0x8000008201,0x947ed0bbb19d999793908d8b87817c7b787672706c676663605d,[],[(35,[(-4,1)])],2,[35],[[(35,1),(44,1),(57,1),(59,1),(66,1),(81,1)]]⟩,
⟨77,0x48000008200,0xcaba9f9d969391908e8b8a878482817f7b72706f6d6c6967666463615d5a,[],[(47,[(5,1)])],2,[47],[[(47,1),(50,1),(51,1),(54,1),(77,1),(81,1)]]⟩,
⟨77,0x48040008000,0x9a99979391908e8b8a858482817f7e7b787675726f6c6967646360,[],[(47,[(20,1)])],2,[47],[[(47,1),(50,1),(54,1),(59,1),(66,1),(72,1),(77,1),(80,1),(81,1),(87,1)]]⟩
]
theorem ex_p77_k0_0_ok : ex_p77_k0_0.all checkExtraCert = true := by rfl
theorem ex_p77_k0_0_map : ex_p77_k0_0.map (fun c => (c.hs, c.pMask)) = [(77,0x8000008201),(77,0x48000008200),(77,0x48040008000)] := by rfl
theorem ex_p77_k0_0_k0 : ex_p77_k0_0.all (fun c => c.fBits.isEmpty) = true := by rfl
def ex_p77_k0 : List ExtraCert := ex_p77_k0_0
theorem ex_p77_k0_ok : ex_p77_k0.all checkExtraCert = true := by
  exact ex_p77_k0_0_ok
theorem ex_p77_k0_map : ex_p77_k0.map (fun c => (c.hs, c.pMask)) = (extraK0ByS (77)).map (fun m => ((77 : Int), m)) := by
  exact ex_p77_k0_0_map
theorem ex_p77_k0_k0 : ex_p77_k0.all (fun c => c.fBits.isEmpty) = true := by
  exact ex_p77_k0_0_k0
def ex_p77_kp_0 : List ExtraCert := [
⟨77,0x8040008200,0x9c94b1918b888582817f7e787572706f,[44,29],[(51,[(11,1),(26,1),(33,-1)]),(59,[(26,-1)]),(50,[(11,1)])],2,[51,44,29],[[(51,1),(57,1),(59,1),(65,1),(66,1),(74,1)],[(44,1),(50,1),(59,1),(66,1),(72,1),(81,1)],[(29,1),(35,1),(50,1),(59,1),(66,1),(72,1),(87,1),(96,1)]]⟩
]
theorem ex_p77_kp_0_ok : ex_p77_kp_0.all checkExtraCert = true := by rfl
theorem ex_p77_kp_0_map : ex_p77_kp_0.map (fun c => (c.hs, c.pMask)) = [(77,0x8040008200)] := by rfl
def ex_p77_kp : List ExtraCert := ex_p77_kp_0
theorem ex_p77_kp_ok : ex_p77_kp.all checkExtraCert = true := by
  exact ex_p77_kp_0_ok
theorem ex_p77_kp_map : ex_p77_kp.map (fun c => (c.hs, c.pMask)) = (extraKposByS (77)).map (fun m => ((77 : Int), m)) := by
  exact ex_p77_kp_0_map

def ex_p78_k0_0 : List ExtraCert := [
⟨78,0x100004200,0x9594928f8e8d8c8b8988868583807f7c7a77767371706e6a676564605e5c5b,[],[(39,[(30,1)])],2,[39],[[(39,1),(44,1),(57,1),(80,1)]]⟩,
⟨78,0x100024200,0xa69f9e95928e8d8c8b89868583807f7c7a777673706e676564605e5c5b,[],[(39,[(15,-1)])],2,[39],[[(39,1),(44,1),(47,1),(57,1),(65,1),(80,1)]]⟩,
⟨78,0x120004200,0x9d9a958f8e8d8c8b8988868583807f7c7a777371706e6a6764605e5c5b,[],[(39,[(27,1)])],2,[39],[[(39,1),(44,1),(57,1),(59,1),(77,1),(80,1)]]⟩,
⟨78,0x120024200,0x9e9c979594938e8d8c89868583807f7c7a7773706e6764605e5c5b,[],[(39,[(25,1)])],2,[39],[[(39,1),(44,1),(47,1),(57,1),(59,1),(65,1),(77,1),(80,1)]]⟩
]
theorem ex_p78_k0_0_ok : ex_p78_k0_0.all checkExtraCert = true := by rfl
theorem ex_p78_k0_0_map : ex_p78_k0_0.map (fun c => (c.hs, c.pMask)) = [(78,0x100004200),(78,0x100024200),(78,0x120004200),(78,0x120024200)] := by rfl
theorem ex_p78_k0_0_k0 : ex_p78_k0_0.all (fun c => c.fBits.isEmpty) = true := by rfl
def ex_p78_k0 : List ExtraCert := ex_p78_k0_0
theorem ex_p78_k0_ok : ex_p78_k0.all checkExtraCert = true := by
  exact ex_p78_k0_0_ok
theorem ex_p78_k0_map : ex_p78_k0.map (fun c => (c.hs, c.pMask)) = (extraK0ByS (78)).map (fun m => ((78 : Int), m)) := by
  exact ex_p78_k0_0_map
theorem ex_p78_k0_k0 : ex_p78_k0.all (fun c => c.fBits.isEmpty) = true := by
  exact ex_p78_k0_0_k0
def ex_p78_kp : List ExtraCert := []
theorem ex_p78_kp_ok : ex_p78_kp.all checkExtraCert = true := by
  rfl
theorem ex_p78_kp_map : ex_p78_kp.map (fun c => (c.hs, c.pMask)) = (extraKposByS (78)).map (fun m => ((78 : Int), m)) := by
  rfl

def ex_p81_k0_0 : List ExtraCert := [
⟨81,0x4000021,0x97969492918f8e8b8988878683807f7d7c7a7473706f6e6d6b6a6661,[],[(30,[(9,-1)])],2,[30],[[(30,1),(35,1),(51,1),(77,1)]]⟩,
⟨81,0x4004021,0x9a97969492918f8b8988878683807f7d7c7a7473706f6e6a6661,[],[(30,[(9,-1)])],2,[30],[[(30,1),(35,1),(44,1),(51,1),(65,1),(77,1)]]⟩,
⟨81,0x21004000,0x9c979695939291908f8e8d8b8887868382817f7c7a787672716d6766646361,[],[(47,[(38,-1)])],2,[47],[[(47,1),(57,1),(72,1),(77,1)]]⟩,
⟨81,0x21004800,0x9897969594939291908f8d88858483827f7e7c7a7675716d6a666463605e,[],[(44,[(33,1)])],2,[44],[[(44,1),(47,1),(57,1),(59,1),(72,1),(77,1)]]⟩,
⟨81,0x21008800,0x9b9a97949392908f8e8d8c8b888584837f7e7c7b7a76716e6d6a656261605e,[],[(35,[(28,-1)])],2,[35],[[(35,1),(39,1),(44,1),(77,1),(81,1),(86,1)]]⟩,
⟨81,0x24000021,0x9a95918f8e8d8b8988868382807f7d7c7a73716f6e6d6b6a,[],[(30,[(25,1)])],2,[30],[[(30,1),(35,1),(51,1),(59,1),(77,1),(80,1)]]⟩
]
theorem ex_p81_k0_0_ok : ex_p81_k0_0.all checkExtraCert = true := by rfl
theorem ex_p81_k0_0_map : ex_p81_k0_0.map (fun c => (c.hs, c.pMask)) = [(81,0x4000021),(81,0x4004021),(81,0x21004000),(81,0x21004800),(81,0x21008800),(81,0x24000021)] := by rfl
theorem ex_p81_k0_0_k0 : ex_p81_k0_0.all (fun c => c.fBits.isEmpty) = true := by rfl
def ex_p81_k0_1 : List ExtraCert := [
⟨81,0x24004021,0x9a979695918f8e8d89868382807f7d7c7a,[],[(30,[(25,1)])],2,[30],[[(30,1),(35,1),(44,1),(51,1),(59,1),(65,1),(77,1),(80,1)]]⟩,
⟨81,0x24008000,0xa19d9a98979593918f8e8c8b8988868583827f7d7c7a,[],[(54,[(25,1)])],2,[54],[[(54,1),(57,1),(65,1),(71,1)]]⟩,
⟨81,0x24008020,0x98959492918f8d8b8988878583827f,[],[(44,[(29,1)])],2,[44],[[(44,1),(47,1),(54,1),(57,1),(65,1),(71,1)]]⟩,
⟨81,0x25004000,0xa09c9a989695939291908f8d8887848382817f7c7a78716d6766646361,[],[(47,[(36,-1)])],2,[47],[[(47,1),(57,1),(59,1),(72,1),(74,1),(77,1)]]⟩,
⟨81,0x25004800,0x979695949392908f8e8d8b88878584837f7e7c7a75716d666361605e,[],[(44,[(35,-1)])],2,[44],[[(44,1),(47,1),(57,1),(72,1),(74,1),(77,1)]]⟩,
⟨81,0x824008000,0xb1a99e9d9c959493918e8c8b89868583827d7a7674706b6a6764,[],[(54,[(30,1)])],2,[54],[[(54,1),(57,1),(65,1),(71,1),(74,1),(77,1)]]⟩
]
theorem ex_p81_k0_1_ok : ex_p81_k0_1.all checkExtraCert = true := by rfl
theorem ex_p81_k0_1_map : ex_p81_k0_1.map (fun c => (c.hs, c.pMask)) = [(81,0x24004021),(81,0x24008000),(81,0x24008020),(81,0x25004000),(81,0x25004800),(81,0x824008000)] := by rfl
theorem ex_p81_k0_1_k0 : ex_p81_k0_1.all (fun c => c.fBits.isEmpty) = true := by rfl
def ex_p81_k0_2 : List ExtraCert := [
⟨81,0x824008020,0x979492918f8d8c8b898785827f7e7d78767473706b676664615e5a58,[],[(44,[(21,1)])],2,[44],[[(44,1),(47,1),(54,1),(57,1),(65,1),(71,1),(74,1),(77,1)]]⟩
]
theorem ex_p81_k0_2_ok : ex_p81_k0_2.all checkExtraCert = true := by rfl
theorem ex_p81_k0_2_map : ex_p81_k0_2.map (fun c => (c.hs, c.pMask)) = [(81,0x824008020)] := by rfl
theorem ex_p81_k0_2_k0 : ex_p81_k0_2.all (fun c => c.fBits.isEmpty) = true := by rfl
def ex_p81_k0 : List ExtraCert := ex_p81_k0_0 ++ ex_p81_k0_1 ++ ex_p81_k0_2
theorem ex_p81_k0_ok : ex_p81_k0.all checkExtraCert = true := by
  unfold ex_p81_k0; simp only [List.all_append, Bool.and_eq_true, ex_p81_k0_0_ok, ex_p81_k0_1_ok, ex_p81_k0_2_ok, and_self]
theorem ex_p81_k0_map : ex_p81_k0.map (fun c => (c.hs, c.pMask)) = (extraK0ByS (81)).map (fun m => ((81 : Int), m)) := by
  unfold ex_p81_k0; simp only [List.map_append, ex_p81_k0_0_map, ex_p81_k0_1_map, ex_p81_k0_2_map]; rfl
theorem ex_p81_k0_k0 : ex_p81_k0.all (fun c => c.fBits.isEmpty) = true := by
  unfold ex_p81_k0; simp only [List.all_append, Bool.and_eq_true, ex_p81_k0_0_k0, ex_p81_k0_1_k0, ex_p81_k0_2_k0, and_self]
def ex_p81_kp : List ExtraCert := []
theorem ex_p81_kp_ok : ex_p81_kp.all checkExtraCert = true := by
  rfl
theorem ex_p81_kp_map : ex_p81_kp.map (fun c => (c.hs, c.pMask)) = (extraKposByS (81)).map (fun m => ((81 : Int), m)) := by
  rfl

def ex_p86_k0_0 : List ExtraCert := [
⟨86,0x1200201,0x9faca390bba2a09993918e8b87858482817f7e7b787573726f6c6966,[],[(29,[(29,-1)])],2,[29],[[(29,1),(30,1),(32,1),(35,1),(39,1),(47,1),(50,1),(54,1),(59,1),(65,1),(66,1),(77,1),(80,1),(81,1)]]⟩,
⟨86,0x41200200,0xb7a08b8a8882817e7c7b78,[],[(81,[(11,1),(14,-1),(20,1),(26,-1)]),(74,[(21,-1),(26,1),(27,1),(29,-1),(36,-1)]),(72,[(14,1),(20,1),(23,-2),(26,-1)]),(66,[(14,2),(20,1),(21,-2),(23,-4),(27,1),(29,-1),(30,1),(33,-1),(35,1)]),(65,[(21,2),(27,-1),(30,-1),(33,1)]),(59,[(14,-1),(20,-1),(23,2),(29,1)]),(57,[(21,-1),(27,1)]),(51,[(21,2),(30,-1)]),(50,[(20,1),(23,-1)]),(44,[(14,-1),(20,2)]),(29,[(20,-1)]),(39,[(21,-1)])],2,[72],[[(29,1),(35,1),(50,1),(59,1),(66,1),(72,1),(87,1),(96,1)]]⟩
]
theorem ex_p86_k0_0_ok : ex_p86_k0_0.all checkExtraCert = true := by rfl
theorem ex_p86_k0_0_map : ex_p86_k0_0.map (fun c => (c.hs, c.pMask)) = [(86,0x1200201),(86,0x41200200)] := by rfl
theorem ex_p86_k0_0_k0 : ex_p86_k0_0.all (fun c => c.fBits.isEmpty) = true := by rfl
def ex_p86_k0 : List ExtraCert := ex_p86_k0_0
theorem ex_p86_k0_ok : ex_p86_k0.all checkExtraCert = true := by
  exact ex_p86_k0_0_ok
theorem ex_p86_k0_map : ex_p86_k0.map (fun c => (c.hs, c.pMask)) = (extraK0ByS (86)).map (fun m => ((86 : Int), m)) := by
  exact ex_p86_k0_0_map
theorem ex_p86_k0_k0 : ex_p86_k0.all (fun c => c.fBits.isEmpty) = true := by
  exact ex_p86_k0_0_k0
def ex_p86_kp : List ExtraCert := []
theorem ex_p86_kp_ok : ex_p86_kp.all checkExtraCert = true := by
  rfl
theorem ex_p86_kp_map : ex_p86_kp.map (fun c => (c.hs, c.pMask)) = (extraKposByS (86)).map (fun m => ((86 : Int), m)) := by
  rfl

def ex_p87_k0_0 : List ExtraCert := [
⟨87,0x100000201,0x989492918f8e8c8b8988868583807f7c7a777674737271706e6a676564625e5c5b,[],[(39,[(30,1)])],2,[39],[[(39,1),(57,1),(71,1),(80,1)]]⟩,
⟨87,0x140000200,0xa19897969492918f8e8c8b8a8988858382807d7c7a7673706e,[],[(21,[(33,1)])],2,[21],[[(21,1),(44,1),(65,1),(86,1),(105,1),(107,1)]]⟩
]
theorem ex_p87_k0_0_ok : ex_p87_k0_0.all checkExtraCert = true := by rfl
theorem ex_p87_k0_0_map : ex_p87_k0_0.map (fun c => (c.hs, c.pMask)) = [(87,0x100000201),(87,0x140000200)] := by rfl
theorem ex_p87_k0_0_k0 : ex_p87_k0_0.all (fun c => c.fBits.isEmpty) = true := by rfl
def ex_p87_k0 : List ExtraCert := ex_p87_k0_0
theorem ex_p87_k0_ok : ex_p87_k0.all checkExtraCert = true := by
  exact ex_p87_k0_0_ok
theorem ex_p87_k0_map : ex_p87_k0.map (fun c => (c.hs, c.pMask)) = (extraK0ByS (87)).map (fun m => ((87 : Int), m)) := by
  exact ex_p87_k0_0_map
theorem ex_p87_k0_k0 : ex_p87_k0.all (fun c => c.fBits.isEmpty) = true := by
  exact ex_p87_k0_0_k0
def ex_p87_kp : List ExtraCert := []
theorem ex_p87_kp_ok : ex_p87_kp.all checkExtraCert = true := by
  rfl
theorem ex_p87_kp_map : ex_p87_kp.map (fun c => (c.hs, c.pMask)) = (extraKposByS (87)).map (fun m => ((87 : Int), m)) := by
  rfl

def ex_p90_k0_0 : List ExtraCert := [
⟨90,0x20028020,0xa199989796959291908f8e8b8887868382817f7c7a787674716a,[],[(44,[(37,1)])],2,[44],[[(44,1),(54,1),(66,1),(80,1)]]⟩,
⟨90,0x24028020,0xa5a1a09f9b9998969291908f8887868382817f7c7a78716d6a,[],[(44,[(30,-1)])],2,[44],[[(44,1),(54,1),(65,1),(66,1),(77,1),(80,1)]]⟩
]
theorem ex_p90_k0_0_ok : ex_p90_k0_0.all checkExtraCert = true := by rfl
theorem ex_p90_k0_0_map : ex_p90_k0_0.map (fun c => (c.hs, c.pMask)) = [(90,0x20028020),(90,0x24028020)] := by rfl
theorem ex_p90_k0_0_k0 : ex_p90_k0_0.all (fun c => c.fBits.isEmpty) = true := by rfl
def ex_p90_k0 : List ExtraCert := ex_p90_k0_0
theorem ex_p90_k0_ok : ex_p90_k0.all checkExtraCert = true := by
  exact ex_p90_k0_0_ok
theorem ex_p90_k0_map : ex_p90_k0.map (fun c => (c.hs, c.pMask)) = (extraK0ByS (90)).map (fun m => ((90 : Int), m)) := by
  exact ex_p90_k0_0_map
theorem ex_p90_k0_k0 : ex_p90_k0.all (fun c => c.fBits.isEmpty) = true := by
  exact ex_p90_k0_0_k0
def ex_p90_kp : List ExtraCert := []
theorem ex_p90_kp_ok : ex_p90_kp.all checkExtraCert = true := by
  rfl
theorem ex_p90_kp_map : ex_p90_kp.map (fun c => (c.hs, c.pMask)) = (extraKposByS (90)).map (fun m => ((90 : Int), m)) := by
  rfl

end Gk04
