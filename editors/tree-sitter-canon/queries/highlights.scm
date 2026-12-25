; Canon highlights, with Helix capture names. The Zed extension carries the
; same queries with Zed's names (editors/zed/languages/canon/highlights.scm).
; Names you define (words, definitions, statement labels) share one colour,
; English text (meanings, quotes) another. The last matching pattern wins,
; so general patterns come first.

(identifier) @variable

(comment) @comment

[
  "use"
  "def"
  "prem"
  "clm"
  "rfte"
  "qstn"
  "rule"
  "obj"
  "unl"
  "pref"
  "from"
  "over"
] @keyword

[
  "every"
  "some"
  "count"
] @keyword.control

[
  "not"
  "and"
  "or"
] @keyword.operator

[
  "ought"
  "may"
  "always"
  "chance"
  "given"
] @function.builtin

[
  "=>"
  "="
  "<"
  "<="
  ">"
  ">="
  "+"
  "-"
  "*"
  "->"
  "\\"
] @operator

[
  "("
  ")"
  "["
  "]"
] @punctuation.bracket

[
  ":"
  ":="
  ","
  "."
] @punctuation.delimiter

(label) @function
(reading [(label) (identifier)] @attribute)

(declaration name: (identifier) @function)
(definition name: (identifier) @function)
(use word: (identifier) @function)
(exception rule: (identifier) @function)
(binder variable: (identifier) @variable.parameter)

(type_variable) @type
(primitive_type) @type.builtin

[
  (meaning)
  (quote)
  (path)
] @string

[
  (number)
  (percentage)
] @constant.numeric
