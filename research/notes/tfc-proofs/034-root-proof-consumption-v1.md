> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

{

  "schema_version": 1,

  "at_utc": "2026-09-11T22:08:51.088378+00:00",

  "parent_status": "OPEN",

  "stage": "B",

  "stage_c_entered": false,

  "lean_executed": false,

  "canonical_registered": false,

  "knowledge_reception": false,

  "whole_parent_completed": false,

  "consumer": "项目内部记录",

  "status": "CONSUMED_ACTUAL_NONAUTHOR_PASS",

  "statement": {

    "path": "原记录 statement-proposed.md",

    "sha256": "80ADA2805301B757B55F497B68499719A1D19DA8529B6F7CCCA7699A8A3154BE",

    "bytes": 2871

  },

  "manuscripts": [

    {

      "path": "原记录 physical-entry-v1.md",

      "sha256": "523A95D00C0E8BFDFBF186AC539560BF9AB33FB2C413DEDE41D16364A19CA62D",

      "bytes": 38319,

      "lines": 759

    },

    {

      "path": "原记录 pair-tightness-v1.md",

      "sha256": "01E09BD0270D4EB71A891989DA9EC86B693AFFF0178524F7F2FC19755C397C92",

      "bytes": 16865,

      "lines": 351

    },

    {

      "path": "原记录 height-interaction-consumer-v1.md",

      "sha256": "ABDAEA7361204D62F0343F57FAE81B956A2904B96456A752946CA50175B7FC71",

      "bytes": 32255,

      "lines": 695

    },

    {

      "path": "原记录 proof-v1.md",

      "sha256": "EDE9867686C406203B0A9DF8F82949531358FC1FDDD9370B44CED839BDAF8359",

      "bytes": 15088,

      "lines": 277

    }

  ],

  "scope": {

    "fixed_before_width": [

      "each integer N>=2",

      "each fixed 0<alpha<1"

    ],

    "width": "There exists ONE delta(N,alpha) with 0<delta<1-alpha/N BEFORE p, every finite q, and all original state choices.",

    "parameters": "2-delta<p<2 and every finite q>2Np/(N+alpha)",

    "conclusion": "Original nonnegative ground states exist at every tuple; any two at the same tuple agree almost everywhere after ONE translation.",

    "original_predicate": "Nonzero nonnegative u in real L2 intersection Lq, unit-coefficient equation a.e., own Pohozaev P=0 and global E minimum over ALL real nonzero competitors on THEIR OWN P=0; exact Gamma-normalized Riesz kernel.",

    "not_added": [

      "fixed density mass",

      "H1",

      "radiality",

      "prior positivity/support/regularity/tail bounds",

      "branch membership",

      "normalized-pair rate",

      "bounded normalized boundary potential",

      "finite integral f^2/a",

      "I=O(Z^2)",

      "small KZ",

      "global boundary C1"

    ],

    "excluded": [

      "N=1",

      "alpha=0",

      "alpha=1",

      "p=2",

      "q=infinity as an original parameter",

      "uniformity in N or alpha",

      "numerical width",

      "whole parent resolution"

    ]

  },

  "review": {

    "path": "原记录 report.md",

    "sha256": "2447EA2B4F0734F5BFA839578B099C388680CD57BD15579414A46778AB74DD6C",

    "bytes": 28477

  },

  "verification": {

    "path": "原记录 verification.json",

    "sha256": "F3D5AB11E90C4AA883052BF294B7EB9351606407620016222593F4408971E08A",

    "bytes": 11856

  },

  "actual_final_receipt": {

    "path": "原记录 final-readback-receipt.json",

    "sha256": "63EA09EF11D8756355F6CE53B72E68C8F18B7256D83ED9AA6BB3F72901DEB78C",

    "bytes": 5585

  },

  "audits": {

    "definition": {

      "verdict": "PASS",

      "evidence": "Report sections1-3,5: exact full-real original own-P class, both returned scales, all-state quantifiers and one width before all finite q."

    },

    "logic": {

      "verdict": "PASS",

      "evidence": "Report sections3-6: physical quotient/saturation/converse; rough lower weight; lattice cross bound; separate opposite/net atom exclusion; strong L1 norm and moments; complete height costs, CrI absorption; actual LOW/RW/LA joins."

    },

    "boundary": {

      "verdict": "PASS",

      "evidence": "N2 corrected disk Hessian and one radial measure; alpha+m=1 logarithmic/harmonic atom exclusion; full finite-p support and both height endpoints; q<=2p equality, regular q0=4 and actual Q_LA union."

    },

    "adversarial": {

      "verdict": "PASS",

      "evidence": "Report section7 table and detailed independent calculations: no hidden finite weighted pair energy, KZ rate, central-volume denominator, lost mass factors, illicit quadratic interaction expansion or infimum of unknown widths."

    }

  },

  "duties": {

    "IC1": {

      "verdict": "PASS",

      "discharge": "physical-entry-v1 sections2-11; report section3"

    },

    "IC2": {

      "verdict": "PASS",

      "discharge": "physical-entry-v1 sections9-11 and pair-tightness-v1 sections2-7; report sections3-4"

    },

    "IC3": {

      "verdict": "PASS",

      "discharge": "height-interaction-consumer-v1 sections2-11, joined to both actual companions; report section5"

    },

    "IC4": {

      "verdict": "PASS",

      "discharge": "proof-v1 sections3-5 with actual GHLM/symmetry/LOW/RW/LA interfaces; report sections2,6"

    },

    "IC5": {

      "verdict": "PASS",

      "discharge": "This one complete nonauthor review of all four manuscripts, including definition/logic/boundary/adversarial audits and actual post-math author-record readback."

    }

  },

  "root_full_semantic_reads": {

    "manuscripts": "Physical74ef30; pair5dabe1; heightd5b031 plus all final diffs9794dd; assembly478e24. project lead is coauthor.",

    "report": "Complete28477-byte report read4c2977.",

    "verification": "Complete11856-byte structured verdict read834f44.",

    "final_receipt": "Complete5585-byte actual receipt readd41f0e."

  },

  "inputs": [

    {

      "path": "原记录 statement-proposed.md",

      "sha256": "80ADA2805301B757B55F497B68499719A1D19DA8529B6F7CCCA7699A8A3154BE",

      "bytes": 2871

    },

    {

      "path": "原记录 entry-consumption.json",

      "sha256": "68B8627C533B50970D8BCF93999504F7AAF192A1CDA8C20EF7B0119DD8CE8F0B",

      "bytes": 46439

    },

    {

      "path": "原记录 physical-entry-v1.md",

      "sha256": "523A95D00C0E8BFDFBF186AC539560BF9AB33FB2C413DEDE41D16364A19CA62D",

      "bytes": 38319

    },

    {

      "path": "原记录 pair-tightness-v1.md",

      "sha256": "01E09BD0270D4EB71A891989DA9EC86B693AFFF0178524F7F2FC19755C397C92",

      "bytes": 16865

    },

    {

      "path": "原记录 height-interaction-consumer-v1.md",

      "sha256": "ABDAEA7361204D62F0343F57FAE81B956A2904B96456A752946CA50175B7FC71",

      "bytes": 32255

    },

    {

      "path": "原记录 proof-v1.md",

      "sha256": "EDE9867686C406203B0A9DF8F82949531358FC1FDDD9370B44CED839BDAF8359",

      "bytes": 15088

    },

    {

      "path": "原记录 mathematical-read-boundary.json",

      "sha256": "82BFC1DF26A03605AC3F51AE22A0BFD572EFC443347AE79BE47395A3FBC08858",

      "bytes": 2365

    },

    {

      "path": "原记录 combined-author-final-receipt-v1.json",

      "sha256": "870A0C0B111656548E0C24904D993677A2EA8EA047500CDBA83C1914FC273018",

      "bytes": 5454

    },

    {

      "path": "原记录 post-math-author-component-bindings.json",

      "sha256": "151DD73B75304BB6FE84BB14341FBA12493A8A2031E71F1FD081146151FB51DA",

      "bytes": 21096

    },

    {

      "path": "原记录 selected-inputs-after.json",

      "sha256": "9D62B827C7DC453682D55096875DB18B82EB97630B762FCB117B11F8B8067B99",

      "bytes": 82516

    },

    {

      "path": "原记录 report.md",

      "sha256": "2447EA2B4F0734F5BFA839578B099C388680CD57BD15579414A46778AB74DD6C",

      "bytes": 28477

    },

    {

      "path": "原记录 verification.json",

      "sha256": "F3D5AB11E90C4AA883052BF294B7EB9351606407620016222593F4408971E08A",

      "bytes": 11856

    },

    {

      "path": "原记录 chronology.json",

      "sha256": "697E13E2343608C6CB378B60A1CC85537B2AF51A38A256BC3D6DC60A22BBE415",

      "bytes": 3185

    },

    {

      "path": "原记录 interpretation.md",

      "sha256": "0EE6818BA0C74093DD3862212700BB7732598A5A7A21CBA4F2DD3C227D9481ED",

      "bytes": 1752

    },

    {

      "path": "原记录 later-manuscript-bindings.json",

      "sha256": "D9D55F35F2EA438E8702D5B2DCB502263C650085994D3D1B39B0E174F2D51BE5",

      "bytes": 1539

    },

    {

      "path": "原记录 pre-final-selected-comparison.json",

      "sha256": "998B8B47FBC6128B3337F7D399BA364A4E4DD2F73B5FDE1CBB847C9A07570A2F",

      "bytes": 77428

    },

    {

      "path": "原记录 selected-inputs-before.json",

      "sha256": "7D1099C47C9DB036A824AE00E140C8921DA8E41DB1E860C5DF28A2F6EC7967F9",

      "bytes": 44148

    },

    {

      "path": "原记录 combined-proof-inputs-v1.json",

      "sha256": "136F68280B9ADBBDB994F5602FBFA923DFAF35D01688D70DCA9B49E59EF6B39F",

      "bytes": 50694

    },

    {

      "path": "原记录 combined-author-inputs-after-v1.json",

      "sha256": "F1FFD61C7D068DE58A1F34E4038933DDD809250209C055EA66A2DB45DA78BB6C",

      "bytes": 52177

    },

    {

      "path": "原记录 receipt.json",

      "sha256": "3AB6F59961B6273480EE45363A8C67FD7D6D2328F7F15171A14C765DBE7CDD38",

      "bytes": 1311

    },

    {

      "path": "原记录 command.log",

      "sha256": "460B01203C3532ECD90ED7B72C8ECBEBF930354A2E179388B50EDBD2B57110CC",

      "bytes": 722

    },

    {

      "path": "原记录 binding-checks-runner.json",

      "sha256": "AE67196108065C968A5E5024020303C568AB79FA526CFEE0EBA0258B3255DFE5",

      "bytes": 139828

    },

    {

      "path": "原记录 report.md",

      "sha256": "CA87CECF1A018A6659DEB80FAA00725021CC558E82047ACDD58A81E0783C7A99",

      "bytes": 18735

    },

    {

      "path": "原记录 chronology.json",

      "sha256": "846A213FCF7616D080D2C816A6F3FEB0582A17958114555BBC788347598CE812",

      "bytes": 5027

    },

    {

      "path": "原记录 selected-before-packet.json",

      "sha256": "F5779B5A8F27A3CC10BF13A3DC42EBBEB944483C7F79C7EDF31395FEA19661AE",

      "bytes": 9726

    },

    {

      "path": "原记录 selected-before-supplemental.json",

      "sha256": "AB89E7B00C99BDC550B1316C7BDD749D53C2DAE7BA42CD6A6659BDE2440E5FD6",

      "bytes": 40770

    },

    {

      "path": "原记录 selected-inputs-after.json",

      "sha256": "F0998930776966647D1494184B95CA88AAD83831570A670F4B4AF004E526720E",

      "bytes": 61949

    },

    {

      "path": "原记录 source-final.json",

      "sha256": "BBEDCA4A1C18C9BA16AAAA8C9F7183238225C3C2B70D7A58760095632A7B1965",

      "bytes": 9105

    },

    {

      "path": "原记录 source-applicability.md",

      "sha256": "C9357D9F5EDED6C01E8B365CDA94E0CC71177643F5DCE18BDFA6621FDEF26BF7",

      "bytes": 19387

    },

    {

      "path": "原记录 reuse-assessment.md",

      "sha256": "663166CD69CB2E00259CD944762E64BFF0D18D572C480FC4E9D872BCC89D6945",

      "bytes": 5681

    },

    {

      "path": "原记录 coverage-final.json",

      "sha256": "FBC12962E924D13EC3A1C609A12E3E1AB52B7470FC496592A45E71448897269B",

      "bytes": 142767

    },

    {

      "path": "原记录 query-map.json",

      "sha256": "E6684E7020BD29476AA5834E0A65D6AC89F70F6F85377ED25280F426A4002F7A",

      "bytes": 7145

    },

    {

      "path": "原记录 runner-spec-final.json",

      "sha256": "F770985E24CF971F035F95960ADD05680D43FD7ECAD38A47B864F44B0CD2704D",

      "bytes": 25339

    },

    {

      "path": "原记录 request.json",

      "sha256": "8D17C87B8D3F8B229335B256D2AAF2CBC026068543D8918A2E19A496AEC85C71",

      "bytes": 26063

    },

    {

      "path": "原记录 receipt.json",

      "sha256": "9A05FFF24E190D4D0FBAAC3BBAADEAF8B35834B45316C6353BFE2D5543E2327B",

      "bytes": 1485

    },

    {

      "path": "原记录 command.log",

      "sha256": "DA90B3DD9233832912C03423C600A6B596E0C6E5D8872C006172CC8D8046BDCF",

      "bytes": 22861

    },

    {

      "path": "原记录 problem_contract.md",

      "sha256": "35CCCE0DF76B68DFB4E51878FA3CEC216A4158DA3855EB83B413B88724B6E803",

      "bytes": 7541

    },

    {

      "path": "state/research-resumption-20260910-tfc-pre-stage-c.json",

      "sha256": "4DA52AB3F43D500BC6E8A12265745EB19DFFD0B6B25EF42C6CEBFDA93D962AC1",

      "bytes": 2655

    },

    {

      "path": "原记录 verification.json",

      "sha256": "8FA4B9F1DA0DEA8D1B3E5F74A4993B5372799172CBAC89B52B5183F086617DC9",

      "bytes": 1101

    },

    {

      "path": "原记录 final-receipt.json",

      "sha256": "F1310B552B071F9D4CE0368A1D96F375D86FACAD78E7CA0C345EFDE1B6BB0627",

      "bytes": 1945

    },

    {

      "path": "原记录 verification.json",

      "sha256": "0F1ACB57AF57D6892E0D2A5AFDB29C83BC4F505B19ABC0AE3DC9C6E8F7C3BAF6",

      "bytes": 3653

    },

    {

      "path": "原记录 final-receipt.json",

      "sha256": "D1C1B2DE56A73B5A6A7CA39B95EBAF73C5FDA3F50740F2855B20829FCE7863A6",

      "bytes": 3755

    },

    {

      "path": "原记录 low-alpha-height-middle-collar-screen-20260911.md",

      "sha256": "BB80E6C4618C667E3102DDA5EE62F4593F61D5148EBAA43B0976005BFB9B5B81",

      "bytes": 21110

    },

    {

      "path": "原记录 left-p2-low-alpha-original-pair-tightness-screen-20260911.md",

      "sha256": "8ED5EBA3E967D0FF234DB5D4BA29566E76E0104B7F1BD278BD0658066714AE71",

      "bytes": 18549

    },

    {

      "path": "原记录 finite-q-consumer-v1.md",

      "sha256": "ADEF201F80F1DB361328E8D313786FAD94BA9DBAB4741AA5CB3695DCFC143B4B",

      "bytes": 38671

    },

    {

      "path": "原记录 internal-result-accepted-v1.json",

      "sha256": "3B2A36AE485BC518715EE0BDC2C3CDB95D50BB994EDE6BD4654D7610B16A65AC",

      "bytes": 4938

    },

    {

      "path": "原记录 verification.json",

      "sha256": "6E041F5C97B2C88E7BD3C7E4B1D3F9371F9D29D6F6F5FA2C512219715F3CC4C4",

      "bytes": 12707

    },

    {

      "path": "原记录 source-admission.json",

      "sha256": "404E504819CC2127ECF2D91A471430F6651FE67FB789606998E1469BB05ECEB3",

      "bytes": 16263

    },

    {

      "path": "原记录 binding-checks.json",

      "sha256": "5C070052853310EC4052173A7688E95375A5B77AAEB773B11CBEB3B5F0AEE5CA",

      "bytes": 170661

    },

    {

      "path": "原记录 orientation-current-before.bin",

      "sha256": "1C21992BEABC5A50A8B52222AB6A5DCD11297A6FCDA822587ECE142C866AEF00",

      "bytes": 318503

    },

    {

      "path": "原记录 final-readback.json",

      "sha256": "D944BC2B09416FB76723FB1A11FDA6BD88839252AEE3C28B2D8D328FA02CED50",

      "bytes": 2646

    },

    {

      "path": "原记录 exact-query-requests.json",

      "sha256": "02EEB0C8F69EE24B13C3D840FDC10CF324B7C11364BA84C979CD62302C0657F8",

      "bytes": 2590

    },

    {

      "path": "原记录 query-receipt.json",

      "sha256": "E53F441DC8877535DDB6772EE5F1A8BD8F769390692D99517FD6D5B398D1782A",

      "bytes": 3857

    },

    {

      "path": "原记录 knowledge-choquard.stdout.txt",

      "sha256": "5D82B80B768B151A8EABEF156EFBF0DC6D3F202EA2B5F415505BC7D7E405097D",

      "bytes": 516

    },

    {

      "path": "原记录 accepted-local.stdout.txt",

      "sha256": "C170DEF2BB5D5AD29A732E5E4E74F78DC3976FDE6E9A021F1DCA08DA2EAC9479",

      "bytes": 22535

    },

    {

      "path": "原记录 orientation-index.json",

      "sha256": "3D6092AD92DCC0BFE02CAA24C9717AF854562F600851090A1F23F24276A4ECB4",

      "bytes": 204731

    },

    {

      "path": "原记录 accepted-local-window.stdout.txt",

      "sha256": "2A31DBA69AAB3B25254451BE20EE896921A8AFD5636978F72AC9C8D68AE0A676",

      "bytes": 5023

    },

    {

      "path": "原记录 reuse-assessment.md",

      "sha256": "42EF308A263023817F8D7956D7E6FDE0AD9D7AE369311E21DA894F0E699AEB58",

      "bytes": 5639

    },

    {

      "path": "原记录 large-q-original-profile-applicability.md",

      "sha256": "C70F6E6A0AA8EC8852A312F5B3885892AAAB8E2645FBE87BA81130C0DB5900F9",

      "bytes": 23543

    },

    {

      "path": "原记录 admission-review.md",

      "sha256": "49952F814012EDB087F4D55AE6163A6B43D2E33AB1E63677D72E0B024E8264C0",

      "bytes": 8925

    },

    {

      "path": "原记录 proof-review.json",

      "sha256": "B74E8BC73D28116D3E4E5E0A70B63EF0C238F4683B230D1716ECECEA39D5CD32",

      "bytes": 7696

    },

    {

      "path": "原记录 source-applicability.md",

      "sha256": "FD5335755C60CDF14340912CD2A1B3130B65F78F5E397107EC0851210B2E3DB6",

      "bytes": 16396

    },

    {

      "path": "原记录 source-admission.json",

      "sha256": "D885BD010BDEF25A34B7445ECB2C446902DFD5BD5318AA27957025FE406DD748",

      "bytes": 16319

    },

    {

      "path": "原记录 consumer-proof.md",

      "sha256": "E6ECAB2D50F4AB1E80A255B268C81323F6036B7CFFB7882520A765C2FCB559A5",

      "bytes": 11293

    },

    {

      "path": "原记录 source-interface.md",

      "sha256": "ADDF1866A71D9A6150BF0F2A63B16B35A81867ABC90D8E97BB082EDE61518970",

      "bytes": 12347

    },

    {

      "path": "原记录 independent-review.md",

      "sha256": "351294E56CB0D13F66FDAC6AEC0722C0F89BB46E0EBDBFDE67F6895677DEFEB6",

      "bytes": 13268

    },

    {

      "path": "原记录 verification.json",

      "sha256": "2179147080CEACAB1E43F521C238CDE6CA18F25290E631C652B05CAAE2217793",

      "bytes": 18767

    },

    {

      "path": "原记录 uniqueness-proof.md",

      "sha256": "CB799A0FC3ED0BCD75FDD67838CC793A0C872918101C27DD6ADBFF3437A6A051",

      "bytes": 22935

    },

    {

      "path": "原记录 composite-manifest.json",

      "sha256": "49CD28F6250DCE8108E169683C44AC998C87868E79600FABB99FF73FCA1245C8",

      "bytes": 75671

    },

    {

      "path": "原记录 statement.md",

      "sha256": "15A28C771E9164945519A8B2C5F509C34DB11604ABF5D59449D08D2C3D3B7519",

      "bytes": 1782

    },

    {

      "path": "原记录 independent-review.md",

      "sha256": "DB06B5158F0C8F99475984545DF55C6605F5804564CF17F8CE5D95973FE7383F",

      "bytes": 28971

    },

    {

      "path": "原记录 verification.json",

      "sha256": "EA0E2A570F804FF9B29E43A6FA50590558264E4CD1CD23AFE2F098458729B33B",

      "bytes": 104698

    },

    {

      "path": "原记录 proof-v1.md",

      "sha256": "DA1A1C62B2B97371CD91036923BD605165A06E2C4D2EB4406875AE9287691A98",

      "bytes": 33747

    },

    {

      "path": "原记录 statement-proposed.md",

      "sha256": "B10B82A50EC931842C045E40EB4A2FE835D25B28AB0E6D3512869EBE14F31CBB",

      "bytes": 3106

    },

    {

      "path": "原记录 internal-result-accepted-v1.json",

      "sha256": "FF97F5E30AAA1C1945261D4418EAB20D7DD57B5A3794721BFAEB58AE8A1AC94C",

      "bytes": 3537

    },

    {

      "path": "原记录 report.md",

      "sha256": "BB11C3255F955067725865589E10A2F9189D37862E5E3135AA189C1BA82CFEE2",

      "bytes": 20124

    },

    {

      "path": "原记录 verification.json",

      "sha256": "549EA049AE44D1A36088DC7DF69B21548462AC1533E63F5A2B60E9BBE7049492",

      "bytes": 7946

    },

    {

      "path": "原记录 root-proof-consumption-v1.json",

      "sha256": "D585E40894F660766202FD29748779D4B0F564746E44375526795505F894A8B7",

      "bytes": 13656

    },

    {

      "path": "原记录 statement-proposed.md",

      "sha256": "59BB45A173C679DC8AC60DE2C40F9F10763A7F4A2E8205E9ED46DBC562FE86E3",

      "bytes": 2574

    },

    {

      "path": "原记录 proof-v1.md",

      "sha256": "DF4E78CC45C642D5A378C51572871CA4341F52C9516A7A59910867E0AD76C74D",

      "bytes": 12584

    },

    {

      "path": "原记录 anchor-kernels-v1.md",

      "sha256": "B42EECE6DA8FC465B3B0F72A34D6C1285517B9F4A81A03CCFD32B11155F5D263",

      "bytes": 45218

    },

    {

      "path": "原记录 root-proof-consumption-v1.json",

      "sha256": "AFF3A8C5642FE7C49EF2636987FCE6F892F3ECC834D79B317456C632D4D27F60",

      "bytes": 22693

    },

    {

      "path": "原记录 report.md",

      "sha256": "E476DED989D0CF8A641E8A2D968F66A1A7916769511AD0590C297B6C621288F4",

      "bytes": 27884

    },

    {

      "path": "原记录 final-output-receipt.json",

      "sha256": "113DD6AB45282A0B96EE55A945F17DE25EFFE135915B41665A054D786ABD015B",

      "bytes": 3756

    },

    {

      "path": "原记录 low-alpha-height-middle-collar-screen-20260911-selected-inputs.json",

      "sha256": "E840939AC0BBB51DABAE988CA2BF7BE5D2703C7E1D9CACB32727064D8B1194B9",

      "bytes": 5206

    },

    {

      "path": "原记录 low-alpha-height-middle-collar-screen-20260911-readback.json",

      "sha256": "DEC5F6FF2CD3F432B7C692488992D46A1160CBBF224EB2D9298588BB91B8D0AF",

      "bytes": 7299

    },

    {

      "path": "原记录 report.md",

      "sha256": "2E9D19009367770CC67044848B4BEEA5642CECF061FAB1404D269A82AD947F86",

      "bytes": 15308

    },

    {

      "path": "原记录 independent-check-results.json",

      "sha256": "FE96B3147278E3F7F6DB65EA1423BA0B1DFAEEEAD0C185E800E1C8ADD7C65663",

      "bytes": 1352

    },

    {

      "path": "原记录 independent-interpretation-freeze.md",

      "sha256": "B0EFC5725537E23256EF345C256A0289B5F0F4A8430C7738A643CF7BF58B449E",

      "bytes": 3381

    },

    {

      "path": "原记录 report.md",

      "sha256": "36D133121329B1E882113BDCE458C4A2794F10A49F7C002C5D5F53DEF88D10E3",

      "bytes": 3694

    },

    {

      "path": "原记录 mathlib.stdout.txt",

      "sha256": "E3B0C44298FC1C149AFBF4C8996FB92427AE41E4649B934CA495991B7852B855",

      "bytes": 0

    },

    {

      "path": "原记录 primary-exact-requests.json",

      "sha256": "1DE5144473ABEFE78EB69CA9755EF9CB6B368E7DCE4CD41385851E48AD3304AB",

      "bytes": 1580

    },

    {

      "path": "原记录 primary-search-1.json",

      "sha256": "52AF3FF7C4CB04ACA9374B147DDA74FBCEC7DEA0C998F5C2AC0613A724D0910C",

      "bytes": 28112

    },

    {

      "path": "原记录 primary-search-2.json",

      "sha256": "C10B4F9FB1E9FF8AD143B1450F31FEAA7C1CBE6802E67FB730FB889AED0FE135",

      "bytes": 29682

    },

    {

      "path": "原记录 primary-open-1.json",

      "sha256": "7D2064343F23C64C9EB2BADD7FD674553C4BE461D8523D8D9875B27EB235C9A0",

      "bytes": 15741

    },

    {

      "path": "原记录 mdpi-targeted-search.json",

      "sha256": "C48CFAA337C853C7CD5BB68AAD537DE5A312D721CD8B8F71E61628639ACFFDD7",

      "bytes": 22099

    },

    {

      "path": "原记录 ghlm-jlms-70115.pdf",

      "sha256": "2F8CC0805CBDA860AEF46199CF43D11DCF5077CBE168E4439CFCF061AD5545B2",

      "bytes": 835214

    },

    {

      "path": "原记录 ghlm-jlms-70115.txt",

      "sha256": "EEBFF9896FBB4A336AFC9BF0D8148F4115D92B082E7A3831D283A744736F740E",

      "bytes": 123428

    },

    {

      "path": "原记录 dyy-1908.09782v1.pdf",

      "sha256": "A77269983D67BC49214B1CEE758A3C700C98615DEEEE7B89B8921DEA59CE7326",

      "bytes": 1013400

    },

    {

      "path": "原记录 dyy-1908.09782v1.txt",

      "sha256": "E43D2CC9267486F3F679967D9F0B00D4D79C51E2EDF42C95EACCC2CADDC88B4C",

      "bytes": 124196

    },

    {

      "path": "原记录 burchard-hajaiej-math0506336v2.pdf",

      "sha256": "FCA498FC4BE4FADD825A688FE0067B45232E099390F2148BF52683337E3544EF",

      "bytes": 220881

    },

    {

      "path": "原记录 burchard-hajaiej-math0506336v2.txt",

      "sha256": "F3B869A80C64CECA4AC96031627F557EF983C146DF31A28DFBE69171EFF4B5FC",

      "bytes": 52224

    },

    {

      "path": "原记录 source-interface.md",

      "sha256": "06F2210612C8F2D7257322C3367834696F26EE71F07BAD04095DF31D6311E0A0",

      "bytes": 6592

    },

    {

      "path": "原记录 symmetry-argument.md",

      "sha256": "1D248BFC72CB4CF8B0161869A03DD14B6D4E97B1FA8E4127230005E98E17C66B",

      "bytes": 6352

    },

    {

      "path": "原记录 verification.json",

      "sha256": "563FC68FADA47236297CBAB088F900901E4BE7DE75026B3A65AC7536D84DE69D",

      "bytes": 12695

    },

    {

      "path": "原记录 independent-review.md",

      "sha256": "F33F96548EB6344DEEA2D222E85C221D8181AD8FF211F52103B49047464B6D8A",

      "bytes": 11516

    },

    {

      "path": "原记录 frank-lieb-1010.5821v3.pdf",

      "sha256": "D725B2CF1332624140D18FD06FDC056269EEC0C5D6767D8307DE91CB1D871528",

      "bytes": 202831

    },

    {

      "path": "原记录 frank-lieb-1010.5821v3.txt",

      "sha256": "E28F073A20467A00EBBCA0757CF802CF33E58A4D99F50D76134451956F9C6A9E",

      "bytes": 27842

    },

    {

      "path": "原记录 source-applicability.md",

      "sha256": "C7E64F43D110547FEA424FB0C6F95888EA3A3967CBA666FA9E0E82C467E4EE39",

      "bytes": 20203

    },

    {

      "path": "原记录 source-semantic-admission.json",

      "sha256": "6FA73648717530A4A4469EE79F2CFE42D025534695143B9C45E5831B94A90B8D",

      "bytes": 7484

    },

    {

      "path": "原记录 uniqueness-proof.md",

      "sha256": "A57DEE2F0A984D13547AC1E2EDF743BD222771AC2E6DA756F1B06989EDCF2FAF",

      "bytes": 18914

    },

    {

      "path": "原记录 lens-convexity-n2.md",

      "sha256": "8A5ED09B926BA96BD898181DC23D1C6D0C8090278D3B26E33F8253693E95D651",

      "bytes": 14674

    },

    {

      "path": "原记录 source-correction-check.md",

      "sha256": "D91295F49627184F80003867925588AF3A4740BA4A2B9163F38E8F2E27BC947D",

      "bytes": 3606

    },

    {

      "path": "原记录 proof-review.md",

      "sha256": "48FC499ECCDEBB2F826DAE7B0C9CC5836683FE4A397764A6EE6E7DC35BE860C2",

      "bytes": 19104

    },

    {

      "path": "原记录 proof-review.json",

      "sha256": "B82721352500EBBCC7B7AABCA7B74F8D90356D86975D32F73B0271AEE7D075D6",

      "bytes": 5320

    },

    {

      "path": "原记录 verification.json",

      "sha256": "14200E96604567B3D8E20A662C7F6D309C6EC4D84CD3AC23EE1928FB702B115C",

      "bytes": 10241

    },

    {

      "path": "原记录 scope-screen.md",

      "sha256": "FBC18A692FE450EB363823869E36F9AE886254E161EAB5599E7DCE5C0C94D5CB",

      "bytes": 3802

    },

    {

      "path": "原记录 cghmv-2003.01093v2.pdf",

      "sha256": "C9E22D60AD9AC3439DBCF8E473338ED41174816BA3A5CA8969DD50A7B8D0F97A",

      "bytes": 922692

    },

    {

      "path": "原记录 cghmv-2003.01093v2.txt",

      "sha256": "19D1C7A516FBDFD1B805507ABA31EB5FF9913B21D7793E77CE97D6D05ACE9875",

      "bytes": 107866

    },

    {

      "path": "原记录 left-p2-regular-window-synthesis-screen-20260911.md",

      "sha256": "CC1E359B0DBA55428A706EB9D85354D0DBD37F7F6D705A7899BBBA9BA522AE72",

      "bytes": 6182

    },

    {

      "path": "原记录 left-p2-finite-q-low-alpha-weighted-kernel-screen-20260911.md",

      "sha256": "9C5FF96FE32363A359658163D5EB8FBBD4CF2E7A57D519C2C251F2D933E29CA1",

      "bytes": 30268

    },

    {

      "path": "原记录 p2-q4-low-alpha-kernel-portability-screen-20260911.md",

      "sha256": "A0599B9222F577BE6A652F017682028780075D4D830449FCDD11F350FB1B3B6A",

      "bytes": 17086

    },

    {

      "path": "原记录 search.json",

      "sha256": "3ED26EA25C13F6DBB11E092D30FD9F67455AA7273C2D6F12D522FB325B03F6DD",

      "bytes": 29294

    },

    {

      "path": "原记录 web-1.json",

      "sha256": "E4D3CD12FF12AF2AD1001AA610FB5F49CDD3D9E71BE5C84144CA69B4F828AA78",

      "bytes": 26215

    },

    {

      "path": "原记录 selected-theorem-reading.json",

      "sha256": "9CE3BCB0579F71F126D5D6889460EC0A2597E3017647EC60D55E6D7612B045D1",

      "bytes": 19968

    },

    {

      "path": "原记录 primary_selected.json",

      "sha256": "D1B21C4DE5ACCF880F0B88B72487F1988CEB3EC406361302C7CB097752BF463D",

      "bytes": 19091

    },

    {

      "path": "原记录 primary_open.json",

      "sha256": "CC81F64E7295AF04463A5EF57DBF4760E0E87E6C85B2C48AE93C830ED9706B23",

      "bytes": 21717

    },

    {

      "path": "原记录 regularity_read.json",

      "sha256": "185FFC7667FCA2AAB2B231625B6F4EEBFE349E024CC97D9F8BDC576588FF7D3F",

      "bytes": 19003

    },

    {

      "path": "原记录 primary-search-2-20260911.json",

      "sha256": "7690F93BBF90CC3DABCE21ED41EBFA4FEC8B7EA3E4F0F95DF27BE769578BDECF",

      "bytes": 28645

    },

    {

      "path": "原记录 primary-followup-1.json",

      "sha256": "7D31C5F30296C26BDEC97EC28644716A3F23A6EA4A04002567015C4BB84B0A4C",

      "bytes": 31021

    },

    {

      "path": "原记录 primary-followup-2.json",

      "sha256": "F9B8A193E20C5A5DAD13E2897DED5B8F1247FD98E2053DCE2F70C3EEC8D9FF33",

      "bytes": 27460

    },

    {

      "path": "原记录 delgadino-vaughan-2310.13221v2.pdf",

      "sha256": "DA37A0823E1F82BC674E410B9E1150700B6CCD61A729DA75F65B7837ECA7313B",

      "bytes": 648793

    },

    {

      "path": "原记录 delgadino-vaughan-2310.13221v2.txt",

      "sha256": "4E91A70A09D29F4798A5F282B7D22F94AE16C5483CB9B55C7EE270562ED09632",

      "bytes": 95349

    },

    {

      "path": "原记录 source-applicability.md",

      "sha256": "09BCB4C5412C457DBA87545D7AF68E118762C58D57CDE10AAB98FB81CF9051A7",

      "bytes": 18886

    },

    {

      "path": "原记录 reuse-assessment.md",

      "sha256": "997E1D2FB449F11898FCAA50CAEC350A5676769A672276D64D598A61792AA408",

      "bytes": 6293

    },

    {

      "path": "原记录 source-author-final-readback.json",

      "sha256": "E3EC166A896DADDCEC1E57FF9321B3E65661E19E214977736110940BFB89A9C5",

      "bytes": 7750

    },

    {

      "path": "原记录 critical-alpha-zero-p2-primary-search-20260911.json",

      "sha256": "9A6A6F4C9B84992776CD84D8DDD45D60CD420118C17F1DEC4FF1CB33A734C828",

      "bytes": 25552

    },

    {

      "path": "原记录 molle-moroz-riey-2026.html",

      "sha256": "B2DD815B464436DE3E0A9163AA4D22007B47FDC884F6B6F46A52F5342B3A4D8F",

      "bytes": 709349

    },

    {

      "path": "原记录 molle-moroz-riey-2026.txt",

      "sha256": "EF81EFA8685AE90273FBC9BA2B5AA9CC21E36A41264DFF89309C2626A2F22A61",

      "bytes": 165357

    },

    {

      "path": "原记录 formal.stdout.txt",

      "sha256": "33EDD894EA488CF78BA880821AC82D7CC46A3AD6C0126F91365F070B6DC42BA8",

      "bytes": 13144

    },

    {

      "path": "原记录 coverage-final.json",

      "sha256": "D80C8F1C249F253F2CDCD5612D0C4BDC8EE9A898F90137956CF67C60DCDAD790",

      "bytes": 105216

    },

    {

      "path": "原记录 source-final.json",

      "sha256": "30B49416A7C0B5E9A73C52533DBE840E4B7296264D33780008BC33B836610C0D",

      "bytes": 9198

    },

    {

      "path": "原记录 coverage-final.json",

      "sha256": "EFE679DF7441E4083BCC43EF908A80F6AB68636B1B579D99F77CD6EF6FDE7C92",

      "bytes": 105530

    },

    {

      "path": "原记录 source-freeze-receipt.json",

      "sha256": "8ABEE752E46ABA2BD8E9F91910BE5F6ADDD3AE54759F24992066BA3457F5680D",

      "bytes": 2317

    },

    {

      "path": "原记录 selected-discovery-reading-v1.md",

      "sha256": "2464F3D6DE374AEF906A2B5F4D6C70C0796BD4A539466899F38C95AECB6255F0",

      "bytes": 6029

    },

    {

      "path": "原记录 query-selected.py",

      "sha256": "FD30746F22563FEF30117531A18660DB983948B56C6CAA4199098E32008CD021",

      "bytes": 3486

    },

    {

      "path": "原记录 orientation-current.json",

      "sha256": "7BDB68E578B5E7E4341ABA16482ED2FC46B590AD1478DEF96EECD2DEA14CEF47",

      "bytes": 313896

    },

    {

      "path": "workflow/research_coverage.py",

      "sha256": "CE97B02F10D5BCA44D5A19B9227FD9823A8661FE71566FA9FD5319B94C00FEAC",

      "bytes": 21633

    },

    {

      "path": "workflow/runner.py",

      "sha256": "DE05ED02E4E6BD7DC684490FEE29FBDC25D3116750E78BA4EDA878DF77A66FC1",

      "bytes": 14521

    },

    {

      "path": "workflow/common.py",

      "sha256": "584FEA234EED2FD98F06D6BACA1584A7FD2D2269DDB211EB9E995375D0168BF7",

      "bytes": 4675

    },

    {

      "path": "workflow/README.md",

      "sha256": "E02F820EB0065FF858E3955F6A179AA05636208232A01B044B496A931882F8C5",

      "bytes": 6466

    },

    {

      "path": "workflow/research-coverage.md",

      "sha256": "C82D7AEEDCC461B729C4717990A52B0EFEA9330C20995961917BB05107115A58",

      "bytes": 7375

    },

    {

      "path": ".claude/skills/research-discovery-coverage/SKILL.md",

      "sha256": "CD2AB57D2FB722570C4507459A556A8792A7399FF01B6B154E744367952DFD74",

      "bytes": 5899

    },

    {

      "path": "原记录 author-source-packet-v1.py",

      "sha256": "49680244DF9142B34B87912FDAD96823936F21A78ED5B3D884C1CA00B9E98791",

      "bytes": 48087

    },

    {

      "path": "原记录 accepted-local.stderr.txt",

      "sha256": "E3B0C44298FC1C149AFBF4C8996FB92427AE41E4649B934CA495991B7852B855",

      "bytes": 0

    },

    {

      "path": "原记录 formal.stderr.txt",

      "sha256": "E3B0C44298FC1C149AFBF4C8996FB92427AE41E4649B934CA495991B7852B855",

      "bytes": 0

    },

    {

      "path": "原记录 knowledge-choquard.stderr.txt",

      "sha256": "E3B0C44298FC1C149AFBF4C8996FB92427AE41E4649B934CA495991B7852B855",

      "bytes": 0

    },

    {

      "path": "原记录 mathlib.stderr.txt",

      "sha256": "E3B0C44298FC1C149AFBF4C8996FB92427AE41E4649B934CA495991B7852B855",

      "bytes": 0

    },

    {

      "path": "原记录 selected-inputs-before-freeze.json",

      "sha256": "1B352775FABDF653D0E054B2281D56F6036D983011BA334128F7011C8D0863C3",

      "bytes": 31989

    },

    {

      "path": "原记录 selected-inputs-after.json",

      "sha256": "3B310CB2A36525766C161E44F98D42C737B7C4F9DC73065AC8BA646F9205D88F",

      "bytes": 37196

    },

    {

      "path": "原记录 source-freeze-receipt.json",

      "sha256": "65B4267D0543E2E1ACBFA41449E91A2F31B3DDC971A381F2723EC0B1FD67DAC1",

      "bytes": 2264

    },

    {

      "path": "原记录 source-author-chronology.json",

      "sha256": "C81B5AF6267157C3382499C893E3B9542C39009B9E23AD9091C0C39BD64E8219",

      "bytes": 3826

    },

    {

      "path": "原记录 source-author-readback.json",

      "sha256": "1C8A5E2A397D01D2C5E23738B1F648B4C8C232D2A98AF9D423487A2454EE2BF9",

      "bytes": 7587

    },

    {

      "path": "原记录 final-source-readback-v1.py",

      "sha256": "2EEE91418F59D55F2599294DFCEDC419462F4B166383929859A92C69B756A2AA",

      "bytes": 8393

    },

    {

      "path": "原记录 chronology.json",

      "sha256": "2742CDB2E7CC5B8A65BFA56A5379A23D4B492E6360C78466822929EDAD73F555",

      "bytes": 2519

    },

    {

      "path": "原记录 inputs-after.json",

      "sha256": "892DCE0A5C8D21E47FC8EE54867C639F858EC8FF3850A8E2D5ACCF6D0D7C26EE",

      "bytes": 16092

    },

    {

      "path": "原记录 inputs-before.json",

      "sha256": "697113DA1EE7F537A24B8BD144A26800AB11628C455B4968236806D0B4705CFD",

      "bytes": 7710

    },

    {

      "path": "原记录 supplemental-inputs-before-finalization.json",

      "sha256": "79E28EDAA8E1904F1134B9FEE8937B4343DFC3B4A202CDBF20335CD73F260603",

      "bytes": 1139

    },

    {

      "path": "原记录 state.json",

      "sha256": "9A027066DF31CB5C618243F2962FDF540E025900600AFCF4F7DA7EE092750C8D",

      "bytes": 75

    },

    {

      "path": "原记录 independent-checks.py",

      "sha256": "612D2CFDE754A690E41DB8C357C762FFACBE93C49F58B471322F6DDF901C6211",

      "bytes": 1941

    },

    {

      "path": "原记录 low-alpha-height-polynomial-cutoff-screen-20260911.md",

      "sha256": "DB32BA11F040A4F92B56444CD71D66FB18D31CD3348F008AF235D4E0C5BE1E20",

      "bytes": 6993

    },

    {

      "path": "原记录 low-alpha-height-polynomial-cutoff-check-20260911.md",

      "sha256": "A227BFC31C40C4ADB06A2E4AB97DF5BE91870E2E11026CF6438839F396EBC385",

      "bytes": 11379

    },

    {

      "path": "原记录 low-alpha-height-polynomial-cutoff-check-20260911-readback.json",

      "sha256": "6088FDD36D10F6AF00864884EFBC7384D1E5E7E937BDB97619C7178D0904DBF6",

      "bytes": 2841

    },

    {

      "path": "原记录 low-alpha-actual-height-comparison-screen-20260911.md",

      "sha256": "69969E7339ED8973E9B24D1E2F135128536EFB1BD2438D48D9567C7A3C396881",

      "bytes": 18884

    },

    {

      "path": "原记录 low-alpha-actual-height-comparison-screen-20260911-readback.json",

      "sha256": "023FF81992FB584B67340C411EF4438E10F5CC444A6D950576663CB2DE55D2C3",

      "bytes": 6343

    },

    {

      "path": "原记录 low-alpha-height-upper-endpoint-screen-20260911.md",

      "sha256": "113F8723DE48E6DDCCA8928066604F4C0F44EAEAE25F183A88709DEF9E0B0550",

      "bytes": 7247

    },

    {

      "path": "原记录 low-alpha-height-far-tail-screen-20260911.md",

      "sha256": "207143B1F36121CAAE38B78DDEB9A576B2A0C7A1E8CF4618902BF3DCC8A9BD37",

      "bytes": 9197

    },

    {

      "path": "原记录 low-alpha-height-endpoint-coauthor-check-20260911.md",

      "sha256": "F44488805A07447AD0D2EB797CE097FEA78E347DB320B994E7139983866CD52E",

      "bytes": 8902

    },

    {

      "path": "原记录 low-alpha-height-endpoint-coauthor-check-20260911-readback.json",

      "sha256": "55EA6DBAA7CA0094EAEA56DBB6AFD2D8BDDFEBB97A9B3C11AB875481D0DCC177",

      "bytes": 4354

    },

    {

      "path": "原记录 2026-09-10--tfc-newton-boundary-entry.md",

      "sha256": "2C7F6D68E9DAADD4552D7320E0169919EFD11145ECC2E7B7AA3614B646A341C5",

      "bytes": 1680

    },

    {

      "path": "原记录 final-receipt.json",

      "sha256": "5C8C1EAC97DEE5926B7A746CEB3A2ADC659C5A1FFE4FEDD0F32DFE9615EA970B",

      "bytes": 4356

    },

    {

      "path": "原记录 physical-author-checks-v1.json",

      "sha256": "E458D65AE15E8C9DE8D2D3F5DC5B0B28895B7DDAEE1C4C8ECC6CDEBFBD1A0FF5",

      "bytes": 6180

    },

    {

      "path": "原记录 physical-author-final-receipt-v1.json",

      "sha256": "DC73D448767276D4260FB295A10FECF7447D1D89CC3D5DD00F3AD9573246CF45",

      "bytes": 7077

    },

    {

      "path": "原记录 physical-author-inputs-before-v1.json",

      "sha256": "ACFB2A4336F698C864D196DB1DB2FBA8FA166A33744D4F003EF07B603925711B",

      "bytes": 8814

    },

    {

      "path": "原记录 physical-author-inputs-after-v1.json",

      "sha256": "012621909221503359F5BD3AF22A1DA7CF048A8DD0A8EC15629F5AF4815EB586",

      "bytes": 9215

    },

    {

      "path": "原记录 height-author-analytic-checks.md",

      "sha256": "4D110AC3FFED1DEE9C8564E2BFD0A8D5253597A58DF78E8396115458C570537C",

      "bytes": 9408

    },

    {

      "path": "原记录 height-author-final-receipt.json",

      "sha256": "5FA31B5512FB3EC4DF5D0546AD57E0D968BAABDE9C679E6E75762BCDE1BC184B",

      "bytes": 9828

    },

    {

      "path": "原记录 height-author-inputs-final.json",

      "sha256": "01D624E05C0C398CD4AB218E6BBEB216CBCE9B647B650B5182106D5F057165C6",

      "bytes": 7030

    },

    {

      "path": "原记录 height-author-inputs-after.json",

      "sha256": "E59F615E3E750FFF609BC179422D4D9959249BA488ED2220CB176A3CDCF0A890",

      "bytes": 14299

    },

    {

      "path": "原记录 physical-author-calculations-v1.json",

      "sha256": "2A844DF168C0DECD26E013458A55D772657FFD411DD46A4F2F45F18E5A834B06",

      "bytes": 10662

    },

    {

      "path": "原记录 physical-author-calculations-v1.py",

      "sha256": "3423EA767A8EDB1DEAB15B64CCCB0135A32746498FC04CC2EADCCCE2C77F46A5",

      "bytes": 4170

    },

    {

      "path": "原记录 physical-author-chronology-v1.json",

      "sha256": "A1B1BF0F677B2BFAF5D42EF4BEEAAFA8F66EFBB7CEEC118C557624B7859BDD39",

      "bytes": 3830

    },

    {

      "path": "原记录 physical-author-consumer-interface-readback-v1.json",

      "sha256": "F3628196CF38B3446120BD2BA3B901B969B1990D67399D58D79844337A4D0CEA",

      "bytes": 2220

    },

    {

      "path": "原记录 height-author-checks.py",

      "sha256": "0423CEF85D52C2D1EF24ABA40B48BE06C136B381BBAE5E2B9628B05B385AFC86",

      "bytes": 3585

    },

    {

      "path": "原记录 height-author-symbolic-checks.json",

      "sha256": "43CB8BBC0A600EF52B6B87F55ACA00C31F8528DA242D9F8A58702EAB60D448BB",

      "bytes": 8623

    },

    {

      "path": "原记录 height-author-inputs-before.json",

      "sha256": "688A7B0B0AF6BF810B8409818799C46F42B6A3625DA180641B19ABAE863C5E2F",

      "bytes": 5163

    },

    {

      "path": "原记录 height-author-chronology.json",

      "sha256": "3C672A1987D6D9B0C72EE57267488074EBBC4BE1875C20C9593CE7EA130FAB1B",

      "bytes": 3595

    },

    {

      "path": "原记录 height-author-final-readback.json",

      "sha256": "66D6CC50ED6F42860737DC2500B3ADDA5CB73C1C27FEBFE4E94C158C455F5A8E",

      "bytes": 3788

    },

    {

      "path": "原记录 height-author-draft-before-final-interface.md",

      "sha256": "453EFAD383615273BF3449A978C17B676CE316756EC931E1A421B3C99E6F7326",

      "bytes": 31910

    },

    {

      "path": "原记录 height-author-draft-before-tail-notation.md",

      "sha256": "2E935CE9012DD59CAD901E42051BDEBCC2B856FFA20481819F126A048F6A3CA9",

      "bytes": 32239

    },

    {

      "path": "原记录 height-author-notation-repair.json",

      "sha256": "47DBDACD3EA26C0C6E0D6E91A51F876D6CF15C0904652287F9E035FF82294EA5",

      "bytes": 463

    },

    {

      "path": "原记录 combined-author-check.py",

      "sha256": "983F67AFD6A0BC32873FE6360D3EE30F143C0670EB23C940C0FEE036E3448846",

      "bytes": 1995

    },

    {

      "path": "原记录 combined-author-runner-spec-v1.json",

      "sha256": "D0F721DEBF0488B4A7AD86D72079B2F42DB2FAE96E84407043D28908CDA019F9",

      "bytes": 39591

    },

    {

      "path": "原记录 request.json",

      "sha256": "55D9F0C0E24A216F550B1F877606B69A80865DE9532E47B0D4AF984BBDF4F14D",

      "bytes": 40229

    },

    {

      "path": "原记录 final-readback-receipt.json",

      "sha256": "63EA09EF11D8756355F6CE53B72E68C8F18B7256D83ED9AA6BB3F72901DEB78C",

      "bytes": 5585

    }

  ],

  "fresh_selected_unique_count": 205,

  "all_match": true,

  "mathematically_accepted_informal": true

}

