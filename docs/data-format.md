# The tables

The tables were found by numerical search. The search is not part of the proof. Lean checks every inequality that the proof needs, for the integers in the tables.

## What is stored

- **All Lean files are stored.** No script in this repository writes one. Many of the tables were written by programs that are not part of it. The proof does not depend on those programs, because Lean checks every property of the numbers that it uses.
- **Long numbers stand in raw files,** `raw/**/*.bin` and `data/rates-*.bin`, which Lean reads with commands such as `rawNat%` for a whole number, `rawSlice%` for a part of one and `rateBlocks%` for blocks of rates.
- **The ten files in `data/lower-inputs/` are text.** Only a script reads them.
- **Some raw files are generated.** A script computes them from stored files. They are never committed, because Git would keep them in every later clone. `.gitignore` names them.

| Generated table | Files | Bytes | Computed from |
| --- | --- | --- | --- |
| `fold-fine` | 716 | 750,310,912 | `features`, `walk-nodes`, `close-fine`, `direct-fine`, `up-fine` |
| `fold-coarse` | 380 | 397,729,280 | `features`, `walk-nodes`, `close-coarse`, `direct-coarse`, `up-coarse` |
| `wide` | 26 | 26,201,760 | `features` |
| `thin` | 26 | 8,297,328 | `features` |
| `psi` | 26 | 26,201,760 | `features`, `u8-walks` |
| `label` | 80 | 25,530,240 | `features`, `label-rows` |
| `ones` | 2 | 1,326,888 | nothing |
| `decode-records` | 234 | 239,514,760 | `decode-edges`, `decode-labels`, `maps` |
| `rates` | 15 | 12,000,000 | the files in `data/lower-inputs/` |
| `copies` | 117 | 1,908,768 | the same |
| `ticks-*` | 4 | 224,448 | the same |
| `source-*` | 20 | 3,072,000 | the same |
| `bill-discounts-discounts` | 5 | 4,627,200 | the same |
| `bills-*` | 147 | 123,772,680 | the same |
| `bill-page-*` | 6 | 135,584 | the same |
| `keep-store-*` | 2 | 2,147,664 | the same |
| `lanes-*` | 179 | 173,028,968 | the same |
| `chart-*` | 214 | 205,818,072 | `lower-certificate` |
| `price-parts`, `price-lines`, `quotes`, `quotes-last` | 33 | 30,135,216 | `lower-certificate` |
| `shards-partners`, `short-lists` | 2 | 112,896 | `lower-certificate`, `lower-settings` |

The inputs of all these tables are 183 files with 62.3 MB.

**Not described here.** This page does not describe the following 23 stored tables. These are their names, and the Lean files that read them:

| Stored tables | Files | Read in |
| --- | --- | --- |
| `u8-gap`, `u8-peak`, `u8-psi`, `u8-redone`, `u8-rows`, `u8-size` | 7 | `Growth1324/Upper/Data/Payments/Columns/Gap.lean` |
| `walk-slot` | 46 | `Growth1324/Upper/Data/Keys/StateRanks.lean` |
| `walk-fine-blank`, `walk-fine-mask`, `walk-fine-offsets`, `walk-fine-root` | 4 | `Growth1324/Upper/Data/Sites/Fine/Plan/AllConstants.lean` |
| `fold-coarse-blank`, `fold-coarse-mask`, `fold-coarse-offsets`, `fold-coarse-root` | 4 | `Growth1324/Upper/Data/Sites/Coarse/Plan/AllConstants.lean` |
| `close-fine-col`, `close-fine-fix`, `close-fine-rep` | 27 | `Growth1324/Upper/Data/Sites/Fine/CloseTables.lean` |
| `close-coarse-col`, `close-coarse-fix`, `close-coarse-rep` | 14 | `Growth1324/Upper/Data/Sites/Coarse/CloseTables.lean` |
| `close-fine-groups`, `close-coarse-groups` | 2 | only in a test, `Tests/Upper/Contours/Close/StoredSamples.lean` |

## Write the generated files

Do this before building modules that need the tables. The full check does it by itself. It needs Python 3.12 or later on a little-endian machine. It needs no package, no network and no Git.

```sh
python3 -I -B scripts/generate            # write the files that are missing
python3 -I -B scripts/generate --files    # compare all files that the manifest lists, write nothing
python3 -I -B scripts/generate --check    # compute everything again, compare, write nothing
```

The last line starts with `PASS` and gives the number of files. Every other end is a failure.

- **Time and memory:** with one process the script took about 10 minutes and up to 0.6 GB. Most of the time goes into the slacks of the lower bound. `--jobs 3` is faster, but each process needs memory of its own. With more than one process, further tasks may still start after a refusal. The script stops with that refusal in any case.
- **Disk:** the 2,234 generated files have 2,032,096,424 bytes, without the overhead of the file system.

The script uses no clock except to print the time taken, and no random numbers. Equal inputs give equal bytes.

**What is refused:**

| Exit status | Reason |
| --- | --- |
| 2 | The manifest has the wrong form, or an input is missing, differs from its hash or has the wrong form. Nothing is computed before the hashes of all inputs agree |
| 1 | A computed part or a file on disk differs from the manifest, or `--files` finds a file missing. With `--files` this also holds for an input |

- A computed part is written only after its hash agrees. It gets its final name only when it is complete.
- An existing file that differs is left as it is. Move it away yourself, then run the script again.
- After a refusal, files that were already written stay. Each of them agrees with the manifest.

The script need not be trusted. The kernel checks the numbers that Lean reads, so wrong bytes make a test fail or give a table that also passes the tests.

`generate` compares every input that a program can need, also when all generated files are there. It does not compare the other stored files. `--files` compares the size and the hash of every file in the manifest. It does not look for files that are not listed. Step 4 of `scripts/check.sh` finds those. On a new clone `--files` has to run after `generate`.

## The manifest

[`data/MANIFEST.tsv`](../data/MANIFEST.tsv) lists every file in `raw/` and `data/` except itself and `data/modules.tsv`, one line for each. The first line names the six columns.

| Column | Meaning |
| --- | --- |
| path | the exact path of the file, starting with `raw/` or `data/`. Each name in it starts with a letter or a digit and has only letters, digits, dots, hyphens and underscores |
| state | `stored` or `generated` |
| table | the name by which a program asks for the file |
| part | number of the part in its table, counted from zero |
| bytes | size of the file |
| sha256 | SHA-256 of the file, 64 small hexadecimal digits |

The columns are separated by one tab, and every line ends with one line feed. The parts of a table stand in order and without gaps. All parts of a table have the same state. No path occurs twice.

The manifest lists every raw file that Lean or a script reads. Step 4 of `scripts/check.sh` compares file hashes with the manifest. Lean checks the properties of the decoded numbers used in the proof. It does not check that they are the only numbers with these properties.

## Add a generated table

`scripts/generate` reads the manifest, compares hashes and writes files. The programs in `scripts/tables/` only compute. They know no path, so a file can move by a change of its line in the manifest.

Each program offers these four things. `folds.py` asks for a tier, `fine` or `coarse`. `columns.py`, `records.py`, `lower.py`, `chart.py` and `prices.py` ask for the name of a table.

| `folds.py` | the other five | Meaning |
| --- | --- | --- |
| `inputs(tier)` | `inputs(table)` | the names of the stored tables that it reads |
| `shape(tier)[1]` | `sizes(table)` | the sizes of all parts |
| `fold_parts(tier, tables, band)` | `parts(table, tables, band)` | yields number and bytes of each part in the range `band`. `tables` maps each input name to the list of its parts |
| `BadInput` | `BadInput` | raised when an input has the wrong form or a number leaves its field |

`parts` of `prices.py` has two more arguments, the programs `chart.py` and `lower.py`. It takes the chart and the marks of the sources from them.

`sites.py` differs. Its files have all 80 sites side by side, so `scripts/generate` first calls `site` for each site and then `parts` with all results.

A new program needs an entry in `recipes` in `scripts/generate`. The script refuses a manifest whose generated tables are not exactly those that it can write.

## The fold tables

There are two tiers. The fine one has m = 174 products in a block and k = 20 features in a product. The coarse one has m = 92 and k = 10.

- **Record:** one for each of the 16,796 sites, in the order of the sites. It has eight blocks, one for each reserve.
- **Block:** 2m+1 numbers. First m products carried from earlier positions, then the value of the reserve, then m products that leave the site.
- **Number:** 128 bits, little-endian, signed, stored with 2^127 added.
- **Parts:** the records without gaps, cut every 2^20 bytes. The last part is shorter.

The stored inputs are little-endian fields with a bias added. Unused bits at the end are zero.

| Table | Fields | Bits | Bias |
| --- | --- | --- | --- |
| `features` | 26 for each site, in parts of 190,650, 190,650 and 55,396 | 44 | 2^42 |
| `close-fine`, `close-coarse`, `direct-*` | 8·k·m, by product, then reserve, then feature | 128 | 2^127 |
| `up-*` | 7 for each reserve, for the features 0 and 20 to 25 | 64 | 2^63 |
| `walk-nodes` | 23,714 nodes | 256 | 0 |

In `features` each site has 26 consecutive fields. Decode each of the three parts separately, least significant bits first. They end with one, one and two bytes of zeros. A field with the unsigned value v stands for (v − 2^42)/2^40.

A node has 32 bytes with these fields. It describes a state of the reader. Node 10 is the empty state. The fold tables use only the site, the child, the next child, the closing site and the opening probability.

| Bits | Meaning |
| --- | --- |
| 0 to 15 | site, if the next field is zero |
| 16 to 23 | zero for a node that has a site |
| 24 to 39 | first child, or zero |
| 40 to 55 | next child of the same parent, or zero |
| 56 to 71 | the state after an opening bracket |
| 72 to 87 | the state after a closing bracket |
| 88 to 103 | the site of the state after a closing bracket. The fold tables use its row of features |
| 104 to 119 | the number of the code `child` of the state |
| 120 to 135 | one more than the number of the code `expire` of the state, or zero if no code is dropped |
| 136 to 167 | the probability of an opening bracket, an integer over 2^30 |
| 168 to 231 | the number g of the state, an integer over 2^30 |
| 232 to 254 | zero |
| 255 | one |

`child` is defined in `Upper/Prices/Letters/OldestBracket` and `expire` in `Upper/Prices/Letters/SingleUse`. [States and codes](#states-and-codes) says in words what they are, and in which order the codes are numbered. The stored table `walk-price` has the price of each code under its number: 64 bits with the bias 2^63, an integer over 2^40.

The comments in `folds.py` describe the calculation and each rounding.

## The packed columns

A packed column is one long number with a lane for each of the 16,796 sites, the first site in the lowest lane. Zeros fill the file up to whole words of 64 bits.

| Table | Part | Number in the lane of a site | Bits in a lane | Bias |
| --- | --- | --- | --- | --- |
| `wide` | feature | this feature | 480 | 2^42 |
| `thin` | feature | this feature | 152 | 2^42 |
| `psi` | feature | this entry of the free-gap row | 480 | 2^374 |
| `label` | label row, in the order of the file names | product of the label row with the 26 features | 152 | 0 |
| `ones` | 0 and 1 | one | 152 and 480 | 0 |

Besides `features`, two stored tables supply these columns:

- **`label-rows`:** 80 rows of 26 coefficients, 64 bits each, with the bias 2^63. Row p belongs to part p of `label`. The Lean table `labelT` has the same numbers. No Lean file reads this file.
- **`u8-walks`:** 32,768 records of 72 bytes, of which the first 16,796 belong to the sites. A record is its number in 8 bytes, then eleven pairs of 45 bits, then zeros. Pair t, from 0 to 10, belongs to the state that the reader reaches from this site with t opening brackets. It has the site after a closing bracket (15 bits) and the probability of an opening bracket over 2^30 (30 bits). The last probability is not used, because further opening brackets no longer change the state. Lean also reads this table, in `Upper/Data/Payments/Columns/Gap`.

The free-gap row of a site is p − (1 − α) K₇p, where p are its features and K₇ reads one token at the reserve 7. Its entries are integers over 2^370. The comments in `columns.py` describe the calculation. Nothing in it is rounded.

## The basis tables

`raw/price` has two stored files with 0.2 MB for the test of the basis in `Upper/Check/Basis`. The numbers are little-endian, with a bias added. The test also reads the generated tables `thin` and `ones`.

| Table | Numbers | Bits | Bias |
| --- | --- | --- | --- |
| `price-reserve` | 2,688 weights of the reserves | 64 | 2^63 |
| `price-major-col` | one stored major column, 16,796 sites | 104 | 2^103 |

## The matrix cells

17 stored files with 1.4 MB belong to `Upper/Check/SiteWalk/Cells`: `raw/fields` and `raw/Growth1324/Upper/Data/Sites`. The numbers are little-endian, m and k are those of the fold tables.

| Table | Numbers | Bits | Bias |
| --- | --- | --- | --- |
| `fields-*-weight` | 8·k·m exact weights, by product, then reserve, then feature | 128 | 2^127 |
| `sites-*-direct` | 8·k·m direct products in the same order | 128 | 2^127 |
| `sites-*-plan-root` | the 8·(2m+1) numbers with which the walk of a tier starts, by reserve | 192 | 2^161 |
| `sites-*-plan-offsets`, `sites-*-plan-mask` | constants for rounding all these numbers at once | 192 | 0 |

The direct products stand here in one file for each tier. The fold tables read them from the files of `raw/slots`, which cut the same matrix into parts. `Upper/Check/Payments/Ranges/PacketPremises` proves that both have the same numbers.

## The payment sites

`raw/pay` has 8 stored files with 3.9 MB for `Upper/Check/Payments/Sites`. The numbers are little-endian without a bias.

| Table | Numbers | Bits | Records in a chunk |
| --- | --- | --- | --- |
| `pay-ranks` | the rank of each state plus one, by the number of the state | 16 | 1,024 |
| `pay-nodes` | eleven numbers for each rank, the first is the weight of the state | 64 | 128 |
| `pay-walks` | eleven pairs for each site: a closing site and a weight | 32 | 128 |
| `pay-label` | 26 numbers for each of the labels 1 to 64 | 64 | one chunk |

Except for `pay-label`, each chunk has its number in front, in 8 bytes, and Lean reads the file with `rawBank%`. This command makes a tree of the chunks and refuses numbers that do not increase. A number or a rank without a record reads as 0. A full chunk of `pay-nodes` has one word for its number and then 128 records of eleven words.

`PacketJoin.Present` in `Upper/Check/Production/Premises/Evidence` states that the tables of the upper bound are stored and that their indexes fit. For the tables `close`, `up`, `direct` and `fold` of both tiers it checks only the headers and the presence of the chunks. A lookup that finds nothing gives a default value, and there are several such values. The upper bound does not use `Present`. It uses the numerical tests on the decoded tables.

## The key records

`raw/Growth1324/Upper/Data/Decode` has 19 stored files with 18.8 MB for `Upper/Check/Keys`. Both tables have one record for each of the 392,348 blocks. The numbers are little-endian without a bias.

| Table | Record |
| --- | --- |
| `decode-edges` | eleven signed numbers of 32 bits: tier, use, copy use and eight codes |
| `decode-owners` | the first key that names the block, 32 bits |

The tier is 0 for fine and 1 for coarse. The use has a bit for each output that is stored, and the copy use a bit for each output that is copied. Each code names a vector that the block reads:

| Code | Vector |
| --- | --- |
| 0 | that of the number one |
| −n | that of label n. The labels count from one |
| 8r + s + 1 | output s of the earlier block r. Both count from zero |

[From configurations to equations](#from-configurations-to-equations) says how to find the block of a configuration, and [Order of the short words](#states-and-codes) which word has which label.

A Lean file cuts such a file into chunks with `rawSlice%`. This command reads some words of a larger file and compares the size of the whole file.

## The records of the rows

The same folder has 236 more files with 241.0 MB for `Upper/Check/Rows`. The numbers are little-endian, and Lean reads them with `rawSlice%` too. A negative number is stored in two's complement.

- **`decode-labels`** is stored. Its two files have the vectors of the labels from 1 to 6,918, 26 signed numbers of 64 bits each. `pay-label` has the first 64 of them.
- **`decode-records`** is generated. `records.py` computes its 234 files.

A block, called a row in `records.py`, reads eight vectors. Each of them is the vector of a label, the output of an earlier block, or the vector of the number one. From these the block gets its gauge and up to eight outputs. A coarse block does not read the output of a fine block itself, but its copy. All numbers of the gauges, outputs and copies are integers over 2^40.

| Folder | Parts of `decode-records` | Record |
| --- | --- | --- |
| `Copies` | 0 to 15 | 74,685 records: a gauge and 26 numbers, all signed, 64 bits |
| `CopyStarts` | 16 and 17 | the number of copy records before each block, and at the end their total, 32 bits |
| `Gauges` | 18 to 20 | the gauge of each block, a signed number of 64 bits |
| `LabelFlags` | 21 | for each label from 0 to 6,918 whether it has a copy, 32 bits. No label has one |
| `OutputStarts` | 22 and 23 | the number of output records before each block, and at the end their total, 32 bits |
| `Outputs` | 24 to 233 | 1,043,642 vectors of 26 signed numbers of 64 bits |

`CopyStarts`, `LabelFlags` and `OutputStarts` have one more number at the end, which is zero.

The outputs of one block stand in the order of their numbers, and so do its copies. This is the order of increasing bits in the use and in the copy use.

One pass over all blocks gives all 234 files. So the script needs the whole pass, also if only one of them is missing. This takes about half a minute. The comments in `records.py` give the calculation and each rounding.

## The coefficients of the row test

`raw/Growth1324/Upper/Data/RowWindows` has 44 stored files with 0.6 MB for `Upper/Check/Rows/Windows`. The test of a row reads the coefficients of the packet in a form that is computed from `raw/maps`. This form is stored, so that Lean computes it only once. The numbers are little-endian, and those that can be negative have a bias.

| Table | Numbers | Bits |
| --- | --- | --- |
| `rowwindows-fine-a`, `rowwindows-coarse-a` | for each of the eight slots its coefficients: 20 rows of 160 in the fine tier, 10 rows of 80 in the coarse one | 64 |
| `rowwindows-fine-c`, `rowwindows-coarse-c` | one constant vector for each slot | 1,664 |
| `rowwindows-fine-h`, `rowwindows-coarse-h` | the 160 and the 80 columns of the square table, each as one long number | 8,832 and 7,552 |
| `rowwindows-fine-s`, `rowwindows-coarse-s` | one scale for each column | 64 |
| `rowwindows-extra-r` | 48 extra coefficients for each slot, the same in both tiers | 1,856 |

`CoefficientTables` in that folder compares every number that a row reads with `raw/maps`.

The table `maps` in `raw/maps` has signed numbers of 64 bits, little-endian without a bias, in units of 2^−40. Here are the places where its parts start, counted in numbers from zero. The letters are those of the paper.

| Part | Fine | Coarse |
| --- | --- | --- |
| T, a square matrix with 160 or 80 rows | 0 | 25,600 |
| W, seven coefficients for each of the eight reserves | 32,000 | 32,056 |
| M, with 14 rows of 160 or 12 rows of 80 | 35,256 | 40,056 |
| μ, 160 or 80 numbers | 37,496 | 41,016 |
| ν, 160 or 80 numbers | 37,656 | 41,096 |
| Z, of the same shape as M | 37,816 | 41,176 |

Four parts are not tied to one tier. The seven coefficients of ω start at 32,112. The 48 extra solutions, with 56 coefficients each, start at 32,119. The matrix Π has two pieces, 10 rows of 10 at 42,136 and ten diagonal entries at 42,236. The [next section](#a-checker-of-your-own-for-the-upper-bound) has the order of the numbers in each part, and the parts for the reserve 7.

## A checker of your own for the upper bound

The paper says what has to be tested. This section says where each number stands, for a reader who writes a program for these tests. The program needs the six stored tables `walk-nodes`, `walk-price`, `features`, `maps`, `decode-edges` and `decode-labels`, and one more number λ for each code, which it can also compute itself. No generated file is needed. Join the parts of a table in the order of the manifest, but decode those of `features` one by one.

| Paper | This page |
| --- | --- |
| state | node |
| short word e, with the function X_e | label |
| equation | block, and row in `records.py` |
| finer and coarser form | fine and coarse tier |
| record r, from 0 to 7 | reserve, and number of an output |
| the function φ_k, k from 1 to 26 | feature k − 1. The features count from zero |
| T₇, T₇′ and γ_w for the record 7 | R, B and λ |
| the vectors a and a′ of D_w | d₀ and d₁ |

### States and codes

`walk-nodes` and `walk-price` have 23,808 records each. The first 23,714 count, and the others are zero.

- **Words of the nodes:** node 10 is the empty state. Bits 56 to 71 lead from s to s⁺, and bits 72 to 87 to s⁻. If a program starts at node 10 and follows both, it finds the word of every node, and each word occurs once. The links to a child and to the next child are not needed for this.
- **Sites:** the empty state and the states that end with a closing bracket have zero in bits 16 to 23 and the number of their site in bits 0 to 15.
- **An opening bracket after ten:** delete the first bracket of s and add an opening bracket at the end. Then delete all complete trees at the beginning, until the word begins with a bracket that is not closed. For example, `[[][][][][][][][][]` becomes `[`.
- **Bits 104 to 119:** the number of the code C(s). Delete the first bracket of s and close the others. The empty state has the empty code, with the number 0.
- **Bits 120 to 135:** zero if s has at most nine opening brackets. If it has ten, delete the first bracket and add an opening bracket at the end. The field is one more than the number of this code.
- **Prices:** H(w) is entry number w of `walk-price`, an integer over 2^40 with the bias 2^63.

**Order of the codes.** Close all brackets of a code. This gives each forest with at most ten vertices once. A forest with fewer vertices comes first. For two forests of the same size, let b be the child forest of the first root and d the rest after the first tree. Compare the sizes of b, then the forests b, then the forests d, always by this rule. The numbers 0 to 5 belong to the empty code, `[]`, `[][]`, `[[]]`, `[][][]` and `[][[]]`.

**Order of the short words.** It is a different one. The labels 1 to 6,918 are the short words in the order of a dictionary, with `[` before `]` and a beginning before the longer word. The labels 1 to 4 are the empty word, `[`, `[[` and `[[[`. Record n − 1 of `decode-labels` has the 26 coefficients of X_e for label n, as integers over 2^40.

### From configurations to equations

No byte file lists the configurations. The Lean files in `Upper/Data/Keys` have such a table, but a program can also find the block of each configuration by its eight successors.

- **Codes of a block:** the last eight numbers of a record of `decode-edges` belong to the reserves r = 0 to 7 at the end of the gap, in this order. No two blocks have the same eight numbers. So make a dictionary from the eight numbers to the number of the block.
- **Codes of a configuration:** go from fewer remaining vertices to more. A successor that is a configuration has the code 8b + r + 1, where b is its block and r is the reserve with which the reader starts there. If nothing is left to read, the code is 0 for the function 1, and −n for X_e with label n. Look the eight codes up. All 520,198 configurations are found, and every block is reached.
- **D_w:** for a code with at most nine vertices start with its forest, no saved forest and the function 1. For a code that consists of a forest p, an opening bracket and a short word e start with p followed by one leaf, no saved forest and the function X_e. D_w is output 0 of the block of this configuration. In `decode-records` this is the record of `Outputs` whose number stands in `OutputStarts` for this block. The empty code has no block, and D = 1 for it.
- **Masks:** an output is used if a block reads it, or if it is a D_w. It is copied if it is the output of a fine block and a coarse block reads it. The two masks in `decode-edges` can be compared with this.

### Matrices in `maps`

All matrices except B are stored row by row, and B is stored column by column. The rows and columns with 160 or 80 places belong to a reserve r and a feature k, at the place 20r + k in the fine tier and 10r + k in the coarse one. Seven coefficients in a row belong to feature 0 and to the features 20 to 25, in this order.

The 48 extra solutions belong to the pairs of a reserve s and a feature k from 20 to 25. The number of a pair is j = 6s + k − 20. Its U is feature k at the reserve s and zero at the others. The seven coefficients of its Y at the reserve r start at 32,119 + 7(8j + r).

These parts belong to the vectors ζ and to the reserve 7:

| Part | Starts at | Form |
| --- | --- | --- |
| Π₀, the first ten rows of Π | 42,136 | 10 rows of 10 |
| Π₁, the diagonal of the last ten rows of Π | 42,236 | 10 numbers |
| Π̂ | 42,256 | 10 rows of 10 |
| R | 34,807 | 20 rows of 20 |
| v | 35,207 | seven coefficients |
| B | 35,214 | six columns, one after the other, for the features 20 to 25 of D_w. Each has seven coefficients. So coefficient t of column j is number 35,214 + 7j + t, with j and t from zero |
| N | 42,356 | 20 rows of 20 |
| s | 42,756 | 20 numbers |

The ten numbers from 42,246 on and the 420 numbers from 42,776 on are not used here.

### The reserve 7

Let w be a code that is not empty, and d the 26 coefficients of D_w. Write d₀ for the first 20 of them and d₁ for the last six. The function Y of the paper for the reserve 7 has the coefficients

R d₀ + B d₁ + λ v

with one number λ for each code. R d₀ has only the features 0 to 19. The numbers λ stand in Lean files and not in a byte file, so the manifest does not list them. They are the numbers after `nat_lit` in the files `Part000.lean` to `Part005.lean` of `Upper/Data/Payments/NormBounds`, from the first to the last, some of them hexadecimal. They are integers over 2^40 in the order of the codes. The number for the empty code is not used, and after 23,714 numbers only zeros follow.

Lean also tests that λ ≥ 0, and that |N d₀|² plus the sum of the squares of the 20 products of s_j and entry j of d₀ is at most λ². The inequalities of the paper do not need this.

**A number λ from the byte files alone.** For a site let p be its 26 features and h = p − (1 − α) K₇p. The table `psi` has the vectors h, as integers over 2^370. A program can also compute K₇p from `walk-nodes`, or from `u8-walks`. The first inequality for Y says α p·d ≤ h·Y, and h·v is positive at every site. So take the largest of zero and the numbers

(α p·d − h·(R d₀ + B d₁)) / (h·v)

over all sites, and round it up to a multiple of 2^−40. With this λ the first inequality holds. Then test the second one, Y ≤ H(w) after the rounding of the paper. It holds for the D_w of `decode-records`, because this λ is at most the stored one and no coefficient of v is negative. The additional test with N and s can fail.

### Rounding of the rows

The tests of an equation leave some room for γ, γ′ and the coefficients. The files of `decode-records` follow from this choice. Let u = 2^−40.

- **γ:** take the components of Ma and the numbers μ_{r,k}(a_{r,k} − a_{r−1,k}). Round the absolute value of each one up to a multiple of u. Then compute the length of the vector of these rounded numbers and round it up to a multiple of u.
- **γ′:** the same with the 20 components of Πc′.
- **Coefficients of a bound:** round feature 0 up and add 2u. Round the other features below 20 to the nearest multiple of u, and a half up. Round the features 20 to 25 up. In the coarse tier the features 10 to 19 are zero.
- **Coefficients of a copy:** keep the features 1 to 9 and set the features 10 to 19 to zero. Add γ′ω, and round feature 0 and the features 20 to 25 up. Here nothing more is added.

Another choice is as good if it passes the tests of the paper. The hashes are then different.

## The range tables

`raw/slots` has 102 files with 4.0 MB for the range tests in `Upper/Check/Payments/Ranges`.

- Nine files, `direct-fine` and `direct-coarse` in the manifest, hold the matrix of direct products of both tiers. The fold tables are computed from them too.
- The other 93 files, `slots-*` in the manifest, hold the columns of these matrices in lanes, constants of the tests, and masks. **No script writes them.** They are stored as they are, because they are small.

Lean proves about these numbers what the tests need.

## The tables of the lower bound

`lower.py` and `sites.py` compute these tables from ten text files. There are 60,000 labels, 2,400 sources and 80 sites.

- **Label:** a row of the letters 0 to 9 and a to z, which stand for the numbers 0 to 35. The empty label is `-`.
- **Order:** the labels always stand in the order of `labels.order.txt`. The place of a label is its number there, from zero.
- **Source:** a representative of the paper. The sources are numbered from zero, and source n is line n + 3 of `w2400.cert`. A source is written with the same letters as a label, but it need not be a label. Source 1285 on line 1288, `000000078a`, is none of the 60,000 labels.
- **Copy:** one of the 59,649 nonempty labels that have bills. These are the paid labels of the paper. The empty label is the seed. It has bills too, but it is not a copy.
- **Cut:** a beginning of a copy, shorter than the copy itself. It is empty, or it is a copy too and ends with its own length.
- **Path sum:** the total weight of all ways from one gap of a forest to a later one by the ordinary steps of the paper. From the first gap to the last one it is the number R of the paper for the last gap.
- **Depth:** the age of a state in the paper, from 0 to 4. The word *exact* belongs to the case that the forest is the label itself, and *masked* to strict promotion.
- **Site:** site i belongs to the value s′ = (i − 14)/20 of the paper, for i from 0 to 79.
- **Units:** sums, budgets, factors, rates, discounts and bills are integers over 10^16. The two coordinates of a source are integers over 10^8, and the caps in `w2400.cert` are integers over 10^7.

The numbers of a line are separated by one blank.

| Input | Lines | Content |
| --- | --- | --- |
| `settings.json` | | the power of the discounts and the budget of the seed. The script does not read the other entries |
| `w2400.cert` | 62,402 | line 2: five caps for each label, one for each depth, in the order of the labels. Lines 3 to 2,402: the sources, each with its forest, its budget B_𝔞 and the two coordinates of p_𝔞. The script takes no number from the other lines |
| `labels.order.txt` | 60,000 | the labels |
| `labels.rates.txt` | 60,000 | label and ten rates, two for each of five depths: the exact rate, then the rate for strict promotion. The line of the empty label has the base rate |
| `labels.copies.txt` | 60,000 | label, number of its source, factor, budget, and 1 if the label has bills, otherwise 0. The budget of a copy is the budget of its source times the factor, rounded down |
| `labels.gaps.txt` | 60,000 | label, kind, kept gaps as a bit mask, and two lists of the deleted gaps. The script reads the kind and the last list |
| `keep.txt` | 60,000 | label and kept sum |
| `left.txt`, `right.txt` | 59,649 | one line for each copy: its label, and one number for each of its cuts, from the shortest cut to the longest. For a cut with k letters this is a bound for the path sum from gap max(1, k) to the last gap of the copy, from below in `left.txt` and from above in `right.txt` |
| `runs.txt` | 14,743 | label, and the bounds of the path sum of the whole label from below and from above |

**The budget of the seed in `w2400.cert` is out of date.** Line 3 says 2891032493643304. The right number is 2891032494135920, in `settings.json` and in line 1 of `labels.copies.txt`. The two coordinates in line 3 are right.

**An example.** These two lines belong to the label `000023408a`:

```text
000023408a 448 12535663084958566 22432760295430702 1
000023408a copy 1788 1,8 1,7
```

The first one is in `labels.copies.txt`. Source 448 is line 451 of `w2400.cert`, with the forest `00023458`. The second one is in `labels.gaps.txt`. The gaps 1 and 8 of the label are deleted. When gap 1 is gone, the old gap 8 has the number 7. So the first list has the original numbers, and the second one the numbers at the moment of the deletion, from left to right. A dash is an empty list. Bit k of the mask is set if gap k is kept, for k from 1 to the number of letters. Gap 0 has no bit.

Only the last field of `labels.copies.txt` decides whether a label has bills. The labels `0023456789abd` and `0123456789abd` have lists of gaps, but their kind is `skip` and their last field is 0. A label of the kind `none` has −1 as the number of its source, zeros for the factor and the budget, and dashes for the mask and both lists.

**The bills and the numbers b of the paper.** A stored bill is a lower bound L and an upper bound H, both integers over S = 10^16. Let m be the budget of a copy and d the discount of its source. For each cut let L_i and H_i be the bill of the beginning, and l_i and h_i the numbers in `left.txt` and `right.txt`. Then

L = ⌊(m d − Σ H_i h_i)/S⌋ and H = ⌈(m d − Σ L_i l_i)/S⌉.

The seed has no cuts. The bills give these bounds for b:

| Block | Bounds for b |
| --- | --- |
| a copy with at least two letters | L and H |
| `1` | L plus the lower bill of the seed, and H plus the upper bill of the seed |
| `0`, which is not closed and has no bill | the two bills of the seed. The exact number is B_∅ d_∅ |

The only cut of `1` is the empty beginning, so the seed is subtracted in its bill. The paper subtracts nothing for a block of length one. Do not add the seed again if it is already in a₀.

| Table | What is computed |
| --- | --- |
| `source-*` | the point and the exponent of each source at each site |
| `bill-discounts-discounts` | the discount of each source at each site |
| `bills-bills` | the lower and the upper bill of each copy at each site |
| `bills-pages` | the cuts of each copy, with their bounds |
| `bills-rows`, `copies` | a cell of 32 bytes for each copy: label, source, number of its list of deleted gaps, factor and budget |
| `bill-page-*` | the bills, the cuts and the cells of 64 copies, the bills of the seed, and for each site 10^16 plus the kept sum and the lower bill of the empty label |
| `rates` | the caps and rates of each label, and the largest rate of the label and of all labels that lead to it when first positions are removed. The rates are stored without their last four digits, which are zero |
| `ticks-*` | the sources, and the cells of some labels |
| `keep-store-*`, `lanes-keep` | the kept sums and the path sums |
| `lanes-ups` | the places of the parents of the first 626 labels. The parent of a label with n letters has its first n − 2 letters and then the letter for n − 1 |
| `lanes-sites` | for each nonempty label and each site, the exact and the masked slack at depth zero, and the kept sum plus the lower bill. Record 0 has the floor of the empty label at depth zero twice, and its kept sum alone |
| `lanes-kept` | for each label that is the tail of another one, its five floors at each site |
| `lanes-chain` | for each site the five entries of a chain, which follow from the floors of the empty label, and then 10^16 plus the kept sum and the lower bill of the empty label, as in `bill-page-chain` |

The last three come from `sites.py`. The slacks and the floors depend on each other, and the table is the greatest one that satisfies the rules with no floor above one. The script starts with all floors at one and lowers them until nothing changes.

The comments in both programs give the layout of every record and each rounding.

### The numbers ê of the paper

For each site the paper needs a number ê for each state, one number ê_\* and the numbers V. The text files have none of them. No file has the numbers V, but they follow from the numbers ê, from left to right.

The generated tables have the numbers ê of this release, as integers over 10^16. Let b be 10^16 plus the kept sum of the empty label, and let a be the sum of b and the lower bill of the empty label at the site. These are lower bounds for b₀ and a₀ in the paper.

In `lanes-sites` and `lanes-chain` a record is its number from zero in 8 bytes, and then three numbers of 64 bits for each of the 80 sites. A file has 512 records, and the last file of a table has the rest.

| Table | Record | The three numbers for a site |
| --- | --- | --- |
| `lanes-sites` | the place of the label | the exact slack, the masked slack, and the kept sum plus the lower bill |
| `lanes-chain` | 0 to 4 | an entry of the chain, and two zeros |
| `lanes-chain` | 5 | the number a, and two zeros |

These are the numbers ê:

- **Age 0:** the exact and the masked slack in `lanes-sites`, for the two cases of the paper.
- **Ages 1 to 4:** if ê belongs to one age and r is the rate of the same label and case for the next age, then the number for the next age is ⌊(a·10^16 + b·ê)/r⌋ − 10^16.
- **ê_\*:** the last of the five entries of the chain, in record 4 of `lanes-chain`.

A program can also find such numbers without a generated table. They need not be the same, because every choice that passes the tests of the paper is good. Here is one way that works for these data, in the letters of the paper.

1. The rates and the numbers d_𝔞 are exact. Compute lower bounds for a₀ and b₀, and everything else, as multiples of 10^−28. Round lower bounds down, and round up what is subtracted. Do not use the numbers a and b from above here. At site 1 the difference a₀ − β is only about 1.25 · 10^−16, and a/10^16 is equal to β. So step 5 would give a negative number.
2. Start with zero for all ê and for ê_\*.
3. Compute the numbers V of each label and case from left to right, and test all inequalities of the paper. If they hold, the numbers ê are good.
4. If one of them fails, take new numbers. For age 0 take V_d/r − 1. For the ages 1 to 4 take (a₀ + b₀ê)/r − 1, with the new ê of the age before. Round down, and replace a number below 0 by 0 and a number above 1 by 1.
5. Round the smaller one of 1 and (a₀ − β)/(β − b₀) down and subtract 10^−27. The new ê_\* is the least of this number and all new ê for age 4. Go on with step 3.

## The chart

`chart.py` computes a table with 3,321 rows and 2,498 columns for the prices of the pairs of representatives. It reads only the labels of the 2,400 sources in `w2400.cert`. They decide which labels have a row or a column, and in which order.

Each cell has a lower and an upper end, as integers over 10^24. The file stores the lower end in 128 bits and the difference in 64. A cell follows from shorter rows and columns, and the comments in `chart.py` give the rule and each rounding.

| Table | Content |
| --- | --- |
| `chart-rows` | for each row its label, and the rows of its beginnings and of its last endings |
| `chart-cols` | for each column its label, the columns of its endings and of its blocks, and the row with the same label |
| `chart-row-index`, `chart-col-index` | the number of each row and of each column, to be found by its label |
| `chart-zero` | for each row its cell in column 0 |
| `chart-cells` | all cells, 64 in a record and 16 rows in a file |
| `chart-cells-last` | the number of the last record in each of these files |

Lean tests the rows with the same rule, and the row of the empty label against column 0.

## The prices

`prices.py` computes from the chart one price for each pair of the 2,400 sources, rounded down. It also writes the small tables that the tests of these prices read. The comments in `prices.py` give the formulas, the layout of every record and each rounding.

| Table | Content |
| --- | --- |
| `price-parts` | the 2,475 different parts of the sources. For each part its column, the column of its tail, and its gain |
| `price-lines` | for each source its parts and their weights |
| `quotes` | the prices as integers over 10^16, 32 in a record |
| `quotes-last` | the number of the last record in each of these files |
| `shards-partners` | for each source its budget and its two coordinates, 64 sources in a record |
| `short-lists` | the pairs that need the exact test, because the faster test of a whole page does not accept them. Only the last page of a source has such a list |

Lean compares the parts, the lines and the prices with its own calculation from the chart, and the budgets and coordinates with the list of the sources. A list in `short-lists` need not be the shortest one. A list that lacks such a pair makes the test of its page fail.

## Large numbers

- **Every numeral above 16 KiB is stored as bytes.** Most of them are read with `rawNat%`. Then the Lean file names the byte file and its length in 64-bit words. `rawNat%` refuses a file of another length and puts one numeral into the proof term. Smaller numerals are written in the Lean file, except for some that also stand in byte files.
- The bytes are little-endian. One numeral has at most 1 MiB.
- `rawNat%` need not be trusted, for the same reason as the script.
- The build treats byte files as inputs, so that a changed file is read again.

## Where the tables are

A table that is cut into parts is a folder with the numbered parts and, if something joins them, `Table.lean`. Small tables are a single file. `Data/Facts` holds theorems about the numbers, grouped by test. Some of its parts also define the numbers that they check, for example the intervals for the slope and the blocks of sources.

| Folder or file | Read by |
| --- | --- |
| `Upper/Data/Payments` | the inequalities for the prices, and the walks at the payment sites |
| `Upper/Data/Labels` | the test of the features at every site, and the test of the label marks |
| `Upper/Data/Ranges` | the range tests of the prices |
| `Upper/Data/Keys` | the walk over the tree of states, and the key check |
| `Upper/Data/Rows` | the key check, and the tests of the rows |
| `Upper/Data/Copies` | the test of the copies |
| `Upper/Data/Sites` | the pass over the states and the rows |
| `Upper/Data/Records` | the joins of the stored tables and of the copies. It collects the nine record trees and the tree of coefficients |
| `Lower/Data/Labels`, `Lower/Data/LabelTree`, `Lower/Data/Rates` | both halves of the lower bound |
| `Lower/Data/Copies`, `Lower/Data/Bills`, `Lower/Data/Runs`, `Lower/Data/Sites` | the finite half |
| `Lower/Data/Slope` | the analytic half |
| `Lower/Data/Prices` | the pairs of representatives |
| `Lower/Data/Sources` | the comparison of the lists of sources. It has the label, the budget and the two coordinates of the first 32 sources, with the right budget of the seed |
