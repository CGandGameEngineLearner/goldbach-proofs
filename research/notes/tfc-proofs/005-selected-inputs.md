> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

{
  "schema": "bounded-t0-selected-inputs-v1",
  "created_utc": "2026-09-12T20:24:09.644320+00:00",
  "author": "项目内部记录",
  "status": "AUTHOR_BOUNDED_T0_COMPLETE_PENDING_INDEPENDENT_REVIEW",
  "parent_status": "OPEN",
  "macro_admitted": false,
  "independent_review_of_this_note": false,
  "canonical_publication": false,
  "lean_or_formalization": false,
  "artifact": {
    "path": "原记录 peak-bulk-and-collar-T0.md",
    "sha256": "98E49A065FBA65ABE619C51752E95F465122BB675307B8E6027CA9FC30A32333",
    "bytes": 16936
  },
  "exact_scope": "Fixed N>=2, fixed 1<p<2 and fixed finite q>2p, all original full-real-own-P nonnegative ground states at sufficiently small admissible alpha>0; conditional conclusions for every true unit radial weighted Jacobi kernel in its fixed normalized gauge.",
  "author_conclusions": [
    "Normalized density peak tends to one uniformly over actual-state choices.",
    "Normalized Jacobi weight tends to kappa_0<1 in the interior and zero in the exterior of each fixed transition collar, with a state-uniform bounded decaying envelope.",
    "Every fixed off-collar compression has an eventual norm gap below one.",
    "The exact smooth commutator is O_delta(alpha), and every true unit weighted radial kernel has outside-collar L2 norm O_delta(alpha)."
  ],
  "precise_remaining_debt": "Actual transition-layer operator/equality analysis retaining the full Schur-complement feedback. No kernel exclusion, uniqueness, moving collar width, peak rate, actual layer profile or limiting shell equation is proved.",
  "source_credit_limits": [
    "These are new bounded deductions at retained source-dependent interfaces, not a new external source result or a claim of novelty.",
    "The shape theorem, its GHLM best-constant input and finite-alpha profile entrance keep all existing source-reading and mathematical qualifications.",
    "Previous independent reviews are reused only at their exact stated interfaces; they do not independently review this new T0.",
    "The root proposed the peak/bulk mechanism and smooth-commutator correction; this note develops and checks those suggestions.",
    "The separate root planar model is not a premise.",
    "No source search, CAS, numerical experiment, Lean, validator or publisher was used to establish these deductions."
  ],
  "hash_measurement": "Fresh raw-byte SHA256 measurements after the stated reads; all supplied historical expected hashes matched. This is not a claim of retroactive pre-read pinning.",
  "selected_input_count": 9,
  "selected_inputs": [
    {
      "path": "原记录 statement.md",
      "sha256": "F6153B33AFD4E30C5129F4447F8F4CA6D4327BEF0456F7F140C3F2CF4EAA6FFC",
      "bytes": 3073,
      "used_interface": "Retained exact all-choice original high-q shape declaration.",
      "read_scope": "Full file read during this assignment."
    },
    {
      "path": "原记录 shape-proof.md",
      "sha256": "70BB1B7DBD3DF7347162DBB0E9BEBE44B44A0E579919B5441AB65305597D34E1",
      "bytes": 18734,
      "used_interface": "Exact normalization, full quotient, whole-choice ball limit and retained best-constant limit.",
      "read_scope": "Full file read during this assignment; transitive foundations reused with their existing qualifications."
    },
    {
      "path": "原记录 proof-inputs.json",
      "sha256": "99F4AE93C7A57A92D70B7548B07A4B41FEA9020128E87CAA1A13FC859A74C3B7",
      "bytes": 7824,
      "used_interface": "Frozen source/dependency attribution of retained shape proof.",
      "read_scope": "Full manifest read during this assignment; no claim of a new full read of every transitive primary proof."
    },
    {
      "path": "原记录 proof-review.md",
      "sha256": "89F251329E9EDA27AA14B59398FD5B266C07B06B4BC42F1391943048A062147F",
      "bytes": 14324,
      "used_interface": "Actual full independent informal source-dependent review of the retained shape theorem.",
      "read_scope": "Full human report read during this assignment; its historical pause is not current authorization."
    },
    {
      "path": "原记录 proof-review.json",
      "sha256": "5DFB288304135C2828055D959CAF72B6446FEA4DBB85E4A92982545FB5F70E05",
      "bytes": 14481,
      "used_interface": "Exact structured scope and source-binding companion to the full report.",
      "read_scope": "First 65 lines and targeted scope/binding fields read; full fresh JSON text read is not claimed."
    },
    {
      "path": "原记录 large-q-original-profile-applicability.md",
      "sha256": "C70F6E6A0AA8EC8852A312F5B3885892AAAB8E2645FBE87BA81130C0DB5900F9",
      "bytes": 23543,
      "used_interface": "Every actual original full-real-own-P ground state at q>2p is bounded continuous positive at each finite admissible alpha; quotient transport.",
      "read_scope": "Sections 1-3, lines 1-191, completely read and rechecked; no use of later derivative or tail claims for the new uniform bound."
    },
    {
      "path": "原记录 report.md",
      "sha256": "6BED131FACD52DABF926C7F81501D3D1961C3BCDCCF12A7A69131CA9994B003C",
      "bytes": 21036,
      "used_interface": "Retained independent conditional review consuming the exact original profile and homogeneous weighted-kernel interfaces.",
      "read_scope": "First 85 lines and the previously selected interface portions read in prior bounded work by this same agent; no fresh whole-file reread claimed."
    },
    {
      "path": "原记录 actual-weighted-nodal-consumer-T0.md",
      "sha256": "AA8BA073F5E54865E09D39138B0234A2649C30E935B547C8BDE323FA22E6E188",
      "bytes": 8553,
      "used_interface": "Only the true original homogeneous Jacobi kernel to unit eigenvector identification for sqrt(W) I_alpha sqrt(W).",
      "read_scope": "Full file read in earlier bounded work and fully reread at closeout. Its nodal theorem and UCP are not needed for this note."
    },
    {
      "path": "原记录 actual-weighted-nodal-consumer-review-T0.md",
      "sha256": "E43C1D370876404D474B0B0412DB7830F90DA44CA5D85227DD3A4F3A1915C3FA",
      "bytes": 9771,
      "used_interface": "Independent conditional review of the exact weighted adjoint/operator/kernel identification at unchanged original scope.",
      "read_scope": "Full file read in earlier bounded work and fully reread at closeout. No fresh reproof of its transitive HLS/Fourier foundations is claimed."
    }
  ]
}
