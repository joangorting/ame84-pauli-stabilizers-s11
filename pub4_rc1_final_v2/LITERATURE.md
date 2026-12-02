# Literature check for the s <= 11 statement (Joan, 2 December 2026, 14:05 to 14:20Z)
Method: web searches with general mathematical terms only, and arXiv abstract pages. The LaTeX source of 2401.06618v2 was read (sections 4 and 5). The other papers: abstract only. "Not found" means not found by these searches.

1. (K), the nonexistence of a [[8,0,5]]_4 stabiliser code: Ball, Moreno, Simoens, "Stabiliser codes over fields of even order", arXiv 2401.06618v2. Their argument, section "A [[7,1,4]]_4 code does not exist":
   - computer classification of six solids in PG(7,2) with every two spanning: 341 configurations up to conjugation and permutation; 1,311 solutions for a [[6,2,3]]_4 code;
   - gluing to a [[7,1,4]]_4 code by computer, where every solution contradicts full rank of a block;
   - written in Sage, repeated in GAP (FinInG), with the same results; code on GitHub (robinsimoens/stabiliser-codes-over-fields-of-even-order);
   - their projection lemma gives [[8,0,5]]_4 => [[7,1,4]]_4, so neither exists.
   So our text should cite (K) as a published computer proof with two implementations by the authors, plus our own replications.
2. Z_4-type stabiliser states: the same paper remarks that reduction to F_2 excludes them (no [[8,0,5]]_2).
   New to the room: Wojcik, Makuta, Bruzda, Augusiak, arXiv 2603.18193v3 (28 September 2026): AME states of N = 4n qudits with even local dimension d are not canonical graph states over Z_d. This contains the Z_4 graph case of AME(8,4).
3. New to the room: Cha, arXiv 2603.13442v2: stabiliser AME(n,D) with D = product of prime powers gives stabiliser AME for every sub-product. No consequence for D = 4.
4. AME(8,4) is named as the first open case in Shi et al. arXiv 2608.01011 (known to the room, #686; I saw the search excerpt, not the paper). Pandya arXiv 2611.17216v2 (known, #686): its abstract also gives the nine-party classification. I found nothing that decides AME(8,4).
5. New to the room: Alderson, arXiv 2604.03784v3 (26 November 2026): length-maximal codes over arbitrary alphabets, without linearity or additivity. Codes of integer dimension k. Abstract only; OA(512,8,4,4) has 4^{4.5} rows, so it is not covered by the statement of the abstract. Worth a closer look before any claim about OA(512,8,4,4).
6. Not found: any statement about AME or k-uniform states with a Pauli stabiliser group of given size, or about non-stabiliser ((8,1,5))_4 codes with partial stabiliser symmetry; any statement like Statement V (a Lagrangian on which no Pauli expectation vanishes).
This is not a proof of novelty. A specialist should be asked before anything is claimed as new.
