# Testing order 32 on the published K₆₆ factorizations

The [verified K₆₆ task](https://www.goldbach.tech/problems/perfect-factors-sixty-four/?lemma=L-perfect-factors-sixty-four-k66-perfect-one-factorization) asks for existence. The proposed task asks for a factorization admitting a vertex automorphism of order 32. A vertex automorphism may permute the 65 factors.

This check uses Q31, Q48 and Q64 from [zhengzangw's public tables](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/12876#discussioncomment-20581452). Save the Markdown body of that comment, including the details blocks and the SHA-256 digests. From this directory, run the following command with Python 3.9 or later.

    python3 symmetry.py comment.md

To get the input with the GitHub CLI, the following read-only query selects the comment by its URL.

    gh api graphql -f query='query {
      repository(owner:"CGandGameEngineLearner", name:"goldbach-proofs") {
        discussion(number:12876) { comments(first:100) { nodes { url body } } }
      }
    }' --jq '.data.repository.discussion.comments.nodes[] | select(.url | endswith("#discussioncomment-20581452")) | .body' > comment.md

The script checks each table against its stated digest, checks every edge and checks all 2,080 alternating cycles. The numbers below count vertex permutations by their exact order.

| Table | Group size | 1 | 2 | 4 | 8 | 16 | 32 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Q31 | 64 | 1 | 3 | 36 | 8 | 16 | 0 |
| Q48 | 64 | 1 | 3 | 36 | 8 | 16 | 0 |
| Q64 | 64 | 1 | 3 | 36 | 8 | 16 | 0 |

## Why the list of permutations is exhaustive

Fix a traversal of the cycle formed by rows 0 and 1. Its image under any automorphism is a traversal of the cycle formed by some unordered pair of rows. There are 2,080 target pairs, 66 possible starting vertices and two directions, giving 274,560 candidates per table. Each traversal specifies the images of all vertices. The first two image edges recover the target pair uniquely, and the first edge determines the starting vertex and direction. Each candidate therefore occurs just once.

For any row, the image of its edge incident with vertex 0 belongs to a unique target row. The script tests that the image of every edge of this row has that same target row. Since the vertex map is bijective and the rows partition the edges, successful candidates induce a permutation of the rows. The order of each candidate is the least common multiple of its cycle lengths.

Conjugating by a relabeling preserves element orders. Thus none of the three tables, even after arbitrary vertex and row relabeling, supplies the proposed symmetry. The computation applies only to these tables. It leaves open the existence of a different example with that symmetry.
