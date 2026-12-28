.PHONY: check benchmark

check:
	python3 -m unittest discover -s portsearch_tests -v

benchmark:
	python3 -m portsearch benchmark
