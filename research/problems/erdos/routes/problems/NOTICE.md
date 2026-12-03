The numbered Lean statements and English question descriptions are adapted from [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/tree/b95b16ced8e2afdb809f0f4ce26f54d78ed680e5), distributed under the [Apache License 2.0](LICENSE). Each task links to the original declaration. Local definitions and notation have been adapted for the platform’s Mathlib environment.

Copyright 2025 The Formal Conjectures Authors.
Copyright 2026 The Formal Conjectures Authors.

The numbered question text is from Thomas Bloom’s [Erdős Problems](https://www.erdosproblems.com/), primarily via the [Epoch AI snapshot](https://github.com/Goldbach-Proofs/extended-problem-bank/tree/e838642a91773c1449ea03ea9759f07522ad1cea/Erdos-Lean4/epoch-LeanOpenProblems/apn/data/erdos/metadata/snapshots). The Epoch distribution includes its [MIT license](LICENSE-Epoch). Problems 1218 and 1220 are restated from their partition relations, and problem 1221 follows the question in Formal Conjectures.

## Reviewing an answer

The claim receipt for a question awaiting a target opens a GitHub issue with its original ID and source. Record the specific answer or bound, all hypotheses and quantifiers, and how it addresses the whole original question. Proofs go through the private submission service.

For originals 77, 142, 592, 596, 626, 669, 811 and 1013, [AnswerReview.lean](AnswerReview.lean) gives the Lean predicate to apply to a proposed answer. Each namespace uses the original number. For example, `P1013.answers formula` asks for both an asymptotic equivalent and the consecutive-value limit. Supply an independently described formula, value or class, and explain what it determines. A bound alone leaves the limits in 669 open. The graph with zero edges in 811 has no positive colour count; the predicate uses the original positive-modulus range.

From the repository's `lean/` directory check these definitions with `lake env lean ../research/problems/erdos/routes/problems/AnswerReview.lean`. To prepare a catalogue target after review, specialise the predicate to the accepted answer and include its definitions in the statement so the normal verifier can elaborate it with the project's allowed imports.

To freeze an approved answer, link the issue from a catalogue PR and add the ordinary task source under this directory’s `tasks/` with the same original ID. Reviewers check the mathematical scope against the source. Regenerate the catalogue and run the established Lean catalogue checks. After the merged catalogue is live, the original ID serves the frozen statement. The contributor releases the research claim, updates to the published main revision, claims the same ID again, and submits the proof through the normal verifier.
